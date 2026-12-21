#include "backend/LowSpecPrinter.h"
#include "Support.h"
#include "backend/LeanPrinter.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/raw_ostream.h"

#include <map>
#include <optional>
#include <set>

namespace spolean {

namespace {

using VarSet = std::set<std::string>;
using Lines = std::vector<std::string>;

void append(Lines &To, const Lines &From, unsigned Indent = 0) {
    for (const std::string &L : From)
        To.push_back(std::string(Indent, ' ') + L);
}

/// Appends \p From as a bullet of a proof.
void bullet(Lines &To, const Lines &From) {
    for (size_t I = 0; I < From.size(); I++)
        To.push_back((I ? "  " : "· ") + From[I]);
}

bool isInt(const TypeRef &T) { return T->getKind() == Type::Kind::Int; }

bool isIdent(const std::string &S) {
    if (S.empty() || llvm::isDigit(S[0]))
        return false;
    return llvm::all_of(S, [](char C) { return llvm::isAlnum(C) || C == '_'; });
}

/// \p S as an argument of a function.
std::string arg(const std::string &S) {
    if (S.find(' ') == std::string::npos)
        return S;
    return "(" + S + ")";
}

/// `X.Op Y`, or `BitVec.Op X Y` if X is not an identifier.
std::string method(const std::string &Op, const std::string &X,
                   const std::string &Y) {
    if (isIdent(X))
        return X + "." + Op + " " + arg(Y);
    return "BitVec." + Op + " " + arg(X) + " " + arg(Y);
}

/// Unsigned, like the normal form of `simp`.
std::string literal(const llvm::APInt &V) {
    llvm::SmallString<32> S;
    V.toString(S, 10, false);
    return S.str().str() + "#" + std::to_string(V.getBitWidth());
}

/// What `Pred.cmpInt` computes.
std::string compare(Predicate P, const std::string &A, const std::string &B) {
    std::string Bool;
    switch (P) {
    case Predicate::EQ:
        Bool = arg(A) + " == " + arg(B);
        break;
    case Predicate::NE:
        Bool = arg(A) + " != " + arg(B);
        break;
    case Predicate::UGT:
        Bool = method("ult", B, A);
        break;
    case Predicate::UGE:
        Bool = method("ule", B, A);
        break;
    case Predicate::ULT:
        Bool = method("ult", A, B);
        break;
    case Predicate::ULE:
        Bool = method("ule", A, B);
        break;
    case Predicate::SGT:
        Bool = method("slt", B, A);
        break;
    case Predicate::SGE:
        Bool = method("sle", B, A);
        break;
    case Predicate::SLT:
        Bool = method("slt", A, B);
        break;
    case Predicate::SLE:
        Bool = method("sle", A, B);
        break;
    }
    return "BitVec.ofBool (" + Bool + ")";
}

/// `()`, `a` or `(a, b)`.
std::string tuple(const std::vector<std::string> &Items) {
    if (Items.empty())
        return "()";
    if (Items.size() == 1)
        return Items[0];
    return "(" + llvm::join(Items, ", ") + ")";
}

/// Binds the names in \p Items.
std::string pattern(const std::vector<std::string> &Items) {
    return Items.empty() ? "_" : tuple(Items);
}

/// Binds the proofs of a conjunction.
std::string hypPattern(const std::vector<std::string> &Hyps) {
    if (Hyps.size() <= 1)
        return Hyps.empty() ? "_" : Hyps[0];
    return "⟨" + llvm::join(Hyps, ", ") + "⟩";
}

std::string conj(const std::vector<std::string> &Facts) {
    return Facts.empty() ? "True" : llvm::join(Facts, " ∧ ");
}

/// The local variable \p Var has the value \p Term.
std::string located(const std::string &Var, const std::string &Term) {
    return "l " + quote(Var) + " = some (.int " + arg(Term) + ")";
}

/// The variables an iteration passes to the next one and to the code after
/// the loop.
struct Exits {
    VarSet Next;
    VarSet Brk;
};

void collectUses(const Expr &E, VarSet &Out) {
    std::visit(Overloaded{
                   [&](const VarExpr &V) { Out.insert(V.Name); },
                   [&](const BinaryExpr &B) {
                       collectUses(*B.LHS, Out);
                       collectUses(*B.RHS, Out);
                   },
                   [&](const ICmpExpr &C) {
                       collectUses(*C.LHS, Out);
                       collectUses(*C.RHS, Out);
                   },
                   [&](const CastExpr &C) { collectUses(*C.Operand, Out); },
                   [&](const SelectExpr &S) {
                       collectUses(*S.Cond, Out);
                       collectUses(*S.TrueValue, Out);
                       collectUses(*S.FalseValue, Out);
                   },
                   // The other expressions make the low spec fail anyway.
                   [](const auto &) {},
               },
               E.Value);
}

VarSet loopHead(const LoopStmt &L, const VarSet &After);

/// The variables read before they are assigned when running B[From..] and
/// then, if it falls through, what needs \p Live.
VarSet liveBefore(const Block &B, size_t From, VarSet Live, const Exits &X) {
    for (size_t I = B.size(); I > From; I--) {
        const Stmt &S = *B[I - 1];
        if (const auto *A = S.getIf<AssignStmt>()) {
            Live.erase(A->Dst);
            collectUses(*A->Value, Live);
        } else if (const auto *A = S.getIf<AssumeStmt>()) {
            collectUses(*A->Cond, Live);
        } else if (const auto *If = S.getIf<IfStmt>()) {
            VarSet Then = liveBefore(If->Then, 0, Live, X);
            Live = liveBefore(If->Else, 0, Live, X);
            Live.insert(Then.begin(), Then.end());
            collectUses(*If->Cond, Live);
        } else if (const auto *L = S.getIf<LoopStmt>()) {
            Live = loopHead(*L, Live);
        } else if (S.getIf<BreakStmt>()) {
            Live = X.Brk;
        } else if (S.getIf<ContinueStmt>()) {
            Live = X.Next;
        } else {
            Live.clear();
            if (const auto *R = S.getIf<ReturnStmt>(); R && R->Value)
                collectUses(*R->Value, Live);
        }
    }
    return Live;
}

/// The variables read before they are assigned in an iteration of \p L.
VarSet loopHead(const LoopStmt &L, const VarSet &After) {
    VarSet Head;
    while (true) {
        VarSet Next = liveBefore(L.Body, 0, Head, {Head, After});
        if (Next == Head)
            return Head;
        Head = std::move(Next);
    }
}

void collectAssigned(const Block &B, VarSet &Out) {
    for (const StmtRef &S : B) {
        if (const auto *A = S->getIf<AssignStmt>()) {
            Out.insert(A->Dst);
        } else if (const auto *If = S->getIf<IfStmt>()) {
            collectAssigned(If->Then, Out);
            collectAssigned(If->Else, Out);
        } else if (const auto *L = S->getIf<LoopStmt>()) {
            collectAssigned(L->Body, Out);
        }
    }
}

void collectReads(const Block &B, VarSet &Out) {
    for (const StmtRef &S : B) {
        if (const auto *A = S->getIf<AssignStmt>()) {
            collectUses(*A->Value, Out);
        } else if (const auto *A = S->getIf<AssumeStmt>()) {
            collectUses(*A->Cond, Out);
        } else if (const auto *If = S->getIf<IfStmt>()) {
            collectUses(*If->Cond, Out);
            collectReads(If->Then, Out);
            collectReads(If->Else, Out);
        } else if (const auto *L = S->getIf<LoopStmt>()) {
            collectReads(L->Body, Out);
        } else if (const auto *R = S->getIf<ReturnStmt>(); R && R->Value) {
            collectUses(*R->Value, Out);
        }
    }
}

/// Whether \p B leaves the loop it is in with `brk`.
bool hasBreak(const Block &B) {
    for (const StmtRef &S : B) {
        if (S->getIf<BreakStmt>())
            return true;
        const auto *If = S->getIf<IfStmt>();
        if (If && (hasBreak(If->Then) || hasBreak(If->Else)))
            return true;
    }
    return false;
}

/// Whether the assignment L[I] is followed by copies of its variable and the
/// `ret` of one of them.
bool returnsRightAway(const Block &L, size_t I) {
    VarSet Copies{L[I]->getIf<AssignStmt>()->Dst};
    for (size_t J = I + 1; J < L.size(); J++) {
        if (const auto *A = L[J]->getIf<AssignStmt>()) {
            const auto *V = A->Value->getIf<VarExpr>();
            if (V && Copies.count(V->Name)) {
                Copies.insert(A->Dst);
                continue;
            }
            if (!V && !A->Value->getIf<IntExpr>())
                return false;
            Copies.erase(A->Dst);
            continue;
        }
        const auto *R = L[J]->getIf<ReturnStmt>();
        const auto *V = R && R->Value ? R->Value->getIf<VarExpr>() : nullptr;
        return V && Copies.count(V->Name);
    }
    return false;
}

const char *describe(const Stmt &S) {
    return std::visit(Overloaded{
                          [](const LoadStmt &) { return "load"; },
                          [](const StoreStmt &) { return "store"; },
                          [](const AllocaStmt &) { return "alloca"; },
                          [](const CallStmt &) { return "call"; },
                          [](const AtomicRmwStmt &) { return "atomicrmw"; },
                          [](const CmpXchgStmt &) { return "cmpxchg"; },
                          [](const FenceStmt &) { return "fence"; },
                          [](const auto &) { return "unsupported statement"; },
                      },
                      S.Value);
}

/// Names that a variable must not get.
const VarSet Reserved = {
    "c",      "l",       "m",       "h",       "fun",    "let",    "if",
    "then",   "else",    "match",   "with",    "do",     "return", "for",
    "in",     "at",      "by",      "have",    "show",   "from",   "where",
    "def",    "theorem", "open",    "end",     "mut",    "break",  "continue",
    "unless", "try",     "catch",   "finally", "import", "Type",   "Prop",
    "Sort",   "loop",    "failure", "pure",    "some",   "none",   "program",
    "Fn",     "Sound",   "BitVec",  "BinOp",   "Ctx",    "M",      "LoopStep",
    "true",   "false",   "sorry",   "this"};

class FunctionPrinter {
public:
    explicit FunctionPrinter(const Function &F)
        : F(F), Name(identifier(F.Name)) {}

    /// The low spec, its loops and the proof. Nothing if Error is set.
    Lines print();
    std::string Error;

private:
    /// A variable in the low spec and in the proof. They differ for `let`.
    struct Value {
        std::string Low;
        std::string Proof;
    };
    using Scope = std::map<std::string, Value>;

    /// Partial terms have the type `Option`.
    struct Term {
        std::string Low;
        std::string Proof;
        bool Partial = false;
    };

    /// Where the statements that are being printed are.
    struct Context {
        bool InLoop = false;
        std::vector<std::string> NextVars;
        std::vector<std::string> BreakVars;
        /// Needed after the last statement.
        VarSet After;
        Exits X;
    };

    struct Output {
        Lines Low;
        Lines Proof;
    };

    void fail(const std::string &Message) {
        if (Error.empty())
            Error = Message;
    }
    std::string fresh(const std::string &Var);
    std::string type(const std::string &Var) const {
        return "BitVec " + std::to_string(Bits.at(Var));
    }
    std::string tupleType(const std::vector<std::string> &Vars) const;
    std::string retType() const {
        return RetBits ? "BitVec " + std::to_string(*RetBits) : "Unit";
    }
    std::string toRet() const {
        return RetBits ? "fun r => some (.int r)" : "fun _ => none";
    }

    std::optional<unsigned> bitsOf(const Expr &E) const;
    bool inferBits(const Block &B);

    Term term(const Expr &E, const Scope &S);
    Term operand(const Expr &E, const Scope &S);
    std::string values(const std::vector<std::string> &Vars, const Scope &S);

    /// Prints L[I..].
    Output list(const Block &L, size_t I, Scope S, const Context &C);
    void assign(const AssignStmt &A, bool Returns, Scope &S, Output &Out);
    void ifStmt(const IfStmt &If, const Block &L, size_t I, const Scope &S,
                const Context &C, Output &Out);
    void loopStmt(const LoopStmt &Lp, const Block &L, size_t I, const Scope &S,
                  const Context &C, Output &Out);
    void exit(const Stmt &St, const Scope &S, const Context &C, Output &Out);
    void end(const Scope &S, const Context &C, Output &Out);

    const Function &F;
    std::string Name;
    std::optional<unsigned> RetBits;
    std::map<std::string, unsigned> Bits;
    VarSet Used;
    /// The definitions of the loop bodies, inner loops first.
    std::vector<Lines> Helpers;
    unsigned NextLoop = 0;
};

std::string FunctionPrinter::fresh(const std::string &Var) {
    std::string Base;
    for (char C : Var)
        Base += llvm::isAlnum(C) ? C : '_';
    size_t Start = Base.find_first_not_of('_');
    Base = Start == std::string::npos ? "" : Base.substr(Start);
    if (Base.empty() || llvm::isDigit(Base[0]))
        Base = "v" + Base;
    std::string Name = Base;
    for (unsigned I = 1; Reserved.count(Name) || Used.count(Name); I++)
        Name = Base + "_" + std::to_string(I);
    Used.insert(Name);
    return Name;
}

std::string
FunctionPrinter::tupleType(const std::vector<std::string> &Vars) const {
    if (Vars.empty())
        return "Unit";
    std::vector<std::string> Types;
    for (const std::string &V : Vars)
        Types.push_back(type(V));
    return llvm::join(Types, " × ");
}

std::optional<unsigned> FunctionPrinter::bitsOf(const Expr &E) const {
    if (const auto *V = E.getIf<VarExpr>()) {
        auto It = Bits.find(V->Name);
        if (It == Bits.end())
            return std::nullopt;
        return It->second;
    }
    if (const auto *I = E.getIf<IntExpr>())
        return I->Value.getBitWidth();
    if (const auto *B = E.getIf<BinaryExpr>())
        return B->Bits;
    if (E.getIf<ICmpExpr>())
        return 1;
    if (const auto *C = E.getIf<CastExpr>()) {
        if (!isInt(C->DstTy))
            return std::nullopt;
        return C->DstTy->getBits();
    }
    if (const auto *S = E.getIf<SelectExpr>()) {
        if (std::optional<unsigned> W = bitsOf(*S->TrueValue))
            return W;
        return bitsOf(*S->FalseValue);
    }
    return std::nullopt;
}

/// Finds the width of more variables. Returns whether it found any.
bool FunctionPrinter::inferBits(const Block &B) {
    bool Changed = false;
    for (const StmtRef &S : B) {
        if (const auto *A = S->getIf<AssignStmt>()) {
            if (Bits.count(A->Dst))
                continue;
            if (std::optional<unsigned> W = bitsOf(*A->Value)) {
                Bits[A->Dst] = *W;
                Changed = true;
            }
        } else if (const auto *If = S->getIf<IfStmt>()) {
            Changed |= inferBits(If->Then);
            Changed |= inferBits(If->Else);
        } else if (const auto *L = S->getIf<LoopStmt>()) {
            Changed |= inferBits(L->Body);
        }
    }
    return Changed;
}

FunctionPrinter::Term FunctionPrinter::term(const Expr &E, const Scope &S) {
    auto Both = [](const std::string &T) { return Term{T, T}; };
    return std::visit(
        Overloaded{
            [&](const VarExpr &V) {
                auto It = S.find(V.Name);
                if (It != S.end())
                    return Term{It->second.Low, It->second.Proof};
                fail(V.Name + " is read before it is assigned");
                return Both("_");
            },
            [&](const IntExpr &I) { return Both(literal(I.Value)); },
            [&](const BinaryExpr &B) {
                Term L = operand(*B.LHS, S), R = operand(*B.RHS, S);
                std::string Op = std::string("BinOp.") + getName(B.Op) +
                                 ".eval " + flags(B.Flags) + " ";
                return Term{Op + arg(L.Low) + " " + arg(R.Low),
                            Op + arg(L.Proof) + " " + arg(R.Proof), true};
            },
            [&](const ICmpExpr &C) {
                if (!isInt(C.OperandTy))
                    fail("comparison of pointers");
                Term L = operand(*C.LHS, S), R = operand(*C.RHS, S);
                return Term{compare(C.Pred, L.Low, R.Low),
                            compare(C.Pred, L.Proof, R.Proof)};
            },
            [&](const CastExpr &C) {
                if (!isInt(C.SrcTy) || !isInt(C.DstTy) ||
                    C.Op == CastOp::BitCast)
                    fail("cast between pointers and integers");
                Term A = operand(*C.Operand, S);
                std::string Op =
                    C.Op == CastOp::SExt ? "signExtend" : "setWidth";
                std::string W = std::to_string(C.DstTy->getBits());
                auto Cast = [&](const std::string &X) {
                    if (isIdent(X))
                        return X + "." + Op + " " + W;
                    return "BitVec." + Op + " " + W + " " + arg(X);
                };
                return Term{Cast(A.Low), Cast(A.Proof)};
            },
            [&](const SelectExpr &Sel) {
                Term C = operand(*Sel.Cond, S);
                Term A = operand(*Sel.TrueValue, S);
                Term B = operand(*Sel.FalseValue, S);
                auto Select = [](const std::string &C, const std::string &A,
                                 const std::string &B) {
                    return "if " + arg(C) + " = 1#1 then " + A + " else " + B;
                };
                return Term{Select(C.Low, A.Low, B.Low),
                            Select(C.Proof, A.Proof, B.Proof)};
            },
            [&](const IntrinsicExpr &I) {
                fail("intrinsic " + I.Name);
                return Both("_");
            },
            [&](const UnsupportedExpr &U) {
                fail(U.Description);
                return Both("_");
            },
            [&](const auto &) {
                fail("pointers and aggregates");
                return Both("_");
            },
        },
        E.Value);
}

FunctionPrinter::Term FunctionPrinter::operand(const Expr &E, const Scope &S) {
    Term T = term(E, S);
    if (T.Partial)
        fail("an operand may be undefined");
    return T;
}

/// The low spec values of \p Vars as a tuple.
std::string FunctionPrinter::values(const std::vector<std::string> &Vars,
                                    const Scope &S) {
    std::vector<std::string> Items;
    for (const std::string &V : Vars) {
        auto It = S.find(V);
        if (It == S.end()) {
            fail(V + " is read before it is assigned");
            continue;
        }
        Items.push_back(It->second.Low);
    }
    return Items.size() == 1 ? arg(Items[0]) : tuple(Items);
}

FunctionPrinter::Output FunctionPrinter::list(const Block &L, size_t I, Scope S,
                                              const Context &C) {
    Output Out;
    for (; I < L.size(); I++) {
        const Stmt &St = *L[I];
        if (const auto *A = St.getIf<AssignStmt>()) {
            assign(*A, !C.InLoop && returnsRightAway(L, I), S, Out);
            continue;
        }
        if (const auto *A = St.getIf<AssumeStmt>()) {
            Term T = operand(*A->Cond, S);
            Output Rest = list(L, I + 1, S, C);
            Out.Low.push_back("if " + arg(T.Low) + " = 1#1 then");
            append(Out.Low, Rest.Low, 2);
            Out.Low.push_back("else");
            Out.Low.push_back("  failure");
            Out.Proof.push_back("refine Sound.assume (b := " + T.Proof +
                                ") (by low_eval) ?_");
            append(Out.Proof, Rest.Proof);
            return Out;
        }
        if (const auto *If = St.getIf<IfStmt>()) {
            ifStmt(*If, L, I, S, C, Out);
            return Out;
        }
        if (const auto *Lp = St.getIf<LoopStmt>()) {
            loopStmt(*Lp, L, I, S, C, Out);
            return Out;
        }
        exit(St, S, C, Out);
        return Out;
    }
    end(S, C, Out);
    return Out;
}

/// Lean writes `do let a ← o; return a` as `o`; \p Returns says whether that
/// happens.
void FunctionPrinter::assign(const AssignStmt &A, bool Returns, Scope &S,
                             Output &Out) {
    Term T = term(*A.Value, S);
    if (T.Partial) {
        std::string N = fresh(A.Dst);
        Out.Low.push_back("let " + N + " ← " + T.Low);
        Out.Proof.push_back(std::string("refine Sound.") +
                            (Returns ? "assignOptRet" : "assignOpt") +
                            " (toVal := .int) (fun _ h => by low_eval) fun " +
                            N + " => ?_");
        S[A.Dst] = {N, N};
        return;
    }
    Out.Proof.push_back("refine Sound.assign (v := .int " + arg(T.Proof) +
                        ") (by low_eval) ?_");
    // A copy needs no name of its own.
    if (A.Value->getIf<VarExpr>() || A.Value->getIf<IntExpr>()) {
        S[A.Dst] = {T.Low, T.Proof};
        return;
    }
    std::string N = fresh(A.Dst);
    Out.Low.push_back("let " + N + " := " + T.Low);
    S[A.Dst] = {N, T.Proof};
}

/// Each branch continues with the rest of \p L, as `Exec.ite` does.
void FunctionPrinter::ifStmt(const IfStmt &If, const Block &L, size_t I,
                             const Scope &S, const Context &C, Output &Out) {
    Term T = operand(*If.Cond, S);
    Block Then = If.Then, Else = If.Else;
    Then.insert(Then.end(), L.begin() + I + 1, L.end());
    Else.insert(Else.end(), L.begin() + I + 1, L.end());
    Output TB = list(Then, 0, S, C);
    Output EB = list(Else, 0, S, C);

    Out.Low.push_back("if " + arg(T.Low) + " = 1#1 then");
    append(Out.Low, TB.Low, 2);
    Out.Low.push_back("else");
    append(Out.Low, EB.Low, 2);
    Out.Proof.push_back("refine Sound.ite (b := " + T.Proof +
                        ") (by low_eval) ?_ ?_");
    bullet(Out.Proof, TB.Proof);
    bullet(Out.Proof, EB.Proof);
}

void FunctionPrinter::loopStmt(const LoopStmt &Lp, const Block &L, size_t I,
                               const Scope &S, const Context &C, Output &Out) {
    VarSet After = liveBefore(L, I + 1, C.After, C.X);
    VarSet Head = loopHead(Lp, After);
    VarSet Assigned, Reads;
    collectAssigned(Lp.Body, Assigned);
    collectReads(Lp.Body, Reads);
    bool Breaks = hasBreak(Lp.Body);

    Context Inner;
    Inner.InLoop = true;
    Inner.After = Head;
    Inner.X = {Head, After};
    // Not changed by the loop, but needed in it or after it.
    VarSet Kept;
    for (const std::string &V : Head) {
        if (Assigned.count(V))
            Inner.NextVars.push_back(V);
        else
            Kept.insert(V);
    }
    if (Breaks) {
        for (const std::string &V : After) {
            if (Assigned.count(V))
                Inner.BreakVars.push_back(V);
            else
                Kept.insert(V);
        }
    }
    for (const std::string &V : Head)
        if (!S.count(V))
            fail(V + " is read before it is assigned");
    for (const std::string &V : Kept)
        if (!S.count(V))
            fail(V + " is read before it is assigned");
    if (!Error.empty())
        return;

    // The body is a definition of its own. It gets the variables it reads
    // but does not change as parameters.
    std::string Id = Name + ".loop" + std::to_string(NextLoop++);
    Scope Body;
    std::string Params, Args;
    for (const std::string &V : Kept) {
        if (!Head.count(V))
            continue;
        const Value &Outer = S.at(V);
        if (Reads.count(V) && isIdent(Outer.Low)) {
            Params += " (" + Outer.Low + " : " + type(V) + ")";
            Args += " " + Outer.Low;
        }
        Body[V] = Outer;
    }
    std::vector<std::string> Pattern, Facts, Hyps;
    for (const std::string &V : Inner.NextVars) {
        std::string N = fresh(V);
        Pattern.push_back(N);
        Body[V] = {N, N};
        Facts.push_back(located(V, N));
    }
    for (const std::string &V : Kept)
        Facts.push_back(located(V, S.at(V).Proof));
    for (size_t J = 0; J < Facts.size(); J++)
        Hyps.push_back(fresh("h"));
    Output B = list(Lp.Body, 0, Body, Inner);

    std::string Sigma = tupleType(Inner.NextVars);
    Lines Def{"def " + Id + " (c : Ctx)" + Params + " :",
              "    " + Sigma + " → M c (LoopStep " + arg(Sigma) + " " +
                  arg(tupleType(Inner.BreakVars)) + " " + arg(retType()) + ")",
              "  | " + pattern(Pattern) + " => do"};
    append(Def, B.Low, 4);
    Helpers.push_back(Def);

    // What follows the loop gets the variables of `brk`.
    std::vector<std::string> BrkNames, BrkFacts, BrkHyps;
    Scope Rest = S;
    for (const std::string &V : Assigned)
        Rest.erase(V);
    for (const std::string &V : Inner.BreakVars) {
        std::string N = fresh(V);
        BrkNames.push_back(N);
        BrkFacts.push_back(located(V, N));
        Rest[V] = {N, N};
    }
    for (const std::string &V : Kept)
        if (After.count(V))
            BrkFacts.push_back(located(V, S.at(V).Proof));
    for (size_t J = 0; J < BrkFacts.size(); J++)
        BrkHyps.push_back(fresh("h"));
    Output R;
    if (Breaks)
        R = list(L, I + 1, Rest, C);

    std::string Res = fresh("r");
    Out.Low.push_back("match ← loop (" + Id + " c" + Args + ") " +
                      values(Inner.NextVars, S) + " with");
    if (Breaks) {
        Out.Low.push_back("| .inl " + pattern(BrkNames) + " =>");
        append(Out.Low, R.Low, 2);
    } else {
        Out.Low.push_back("| .inl _ => failure");
    }
    Out.Low.push_back("| .inr " + Res + " => return " +
                      (C.InLoop ? ".ret " : "") + Res);

    Out.Proof.push_back("refine Sound.loop");
    Out.Proof.push_back("  (Γ := fun " + pattern(Pattern) + " l => " +
                        conj(Facts) + ")");
    Out.Proof.push_back(Breaks ? "  (B := fun " + pattern(BrkNames) + " l => " +
                                     conj(BrkFacts) + ")"
                               : "  (B := fun _ _ => False)");
    Out.Proof.push_back("  (toRet := " + toRet() + ") (by low_eval) ?_ ?_ ?_");
    Lines HBody{"intro " + pattern(Pattern) + " l " + hypPattern(Hyps)};
    append(HBody, B.Proof);
    bullet(Out.Proof, HBody);
    Lines HBrk{"intro _ _ h; cases h"};
    if (Breaks) {
        HBrk = {"intro " + pattern(BrkNames) + " l " + hypPattern(BrkHyps)};
        append(HBrk, R.Proof);
    }
    bullet(Out.Proof, HBrk);
    bullet(Out.Proof, {"intro r l m a m' h; cases h; exact ⟨rfl, rfl⟩"});
}

void FunctionPrinter::exit(const Stmt &St, const Scope &S, const Context &C,
                           Output &Out) {
    if (St.getIf<BreakStmt>() || St.getIf<ContinueStmt>()) {
        if (!C.InLoop) {
            fail("brk or cont outside of a loop");
            return;
        }
        if (St.getIf<BreakStmt>()) {
            Out.Low.push_back("return .brk " + values(C.BreakVars, S));
            Out.Proof.push_back("exact Sound.brk ⟨rfl, by low_eval⟩");
            return;
        }
        Out.Low.push_back("return .next " + values(C.NextVars, S));
        Out.Proof.push_back("exact Sound.cont ⟨.inr rfl, by low_eval⟩");
        return;
    }
    if (const auto *R = St.getIf<ReturnStmt>()) {
        std::string Ret = C.InLoop ? "return .ret " : "return ";
        if (!R->Value) {
            Out.Low.push_back(Ret + "()");
            Out.Proof.push_back("exact Sound.retVoid rfl");
            return;
        }
        Term T = operand(*R->Value, S);
        Out.Low.push_back(Ret + arg(T.Low));
        Out.Proof.push_back("exact Sound.ret (by low_eval) rfl");
        return;
    }
    if (St.getIf<UnreachableStmt>()) {
        Out.Low.push_back("failure");
        Out.Proof.push_back("exact Sound.fail");
        return;
    }
    fail(describe(St));
}

/// Falling through ends an iteration, or the function without `ret`.
void FunctionPrinter::end(const Scope &S, const Context &C, Output &Out) {
    if (!C.InLoop) {
        Out.Low.push_back("failure");
        Out.Proof.push_back("exact Sound.fail");
        return;
    }
    Out.Low.push_back("return .next " + values(C.NextVars, S));
    Out.Proof.push_back("exact Sound.nil ⟨.inl rfl, by low_eval⟩");
}

Lines FunctionPrinter::print() {
    if (isInt(F.ReturnTy))
        RetBits = F.ReturnTy->getBits();
    else if (F.ReturnTy->getKind() != Type::Kind::Void)
        fail("the return type is not an integer");

    Scope S;
    std::string Params, Implicit, Args, Locals = "Locals.empty";
    std::vector<std::string> Vals;
    for (const Param &P : F.Params) {
        if (!isInt(P.Ty)) {
            fail("the parameter " + P.Name + " is not an integer");
            continue;
        }
        Bits[P.Name] = P.Ty->getBits();
        std::string N = fresh(P.Name);
        S[P.Name] = {N, N};
        Params += " (" + N + " : " + type(P.Name) + ")";
        Implicit += " {" + N + " : " + type(P.Name) + "}";
        Args += " " + N;
        Vals.push_back(".int " + N);
    }
    // `Locals.ofArgs` sets the first parameter last.
    for (size_t I = F.Params.size(); I-- > 0;) {
        if (!Error.empty())
            break;
        std::string Base = I + 1 == F.Params.size() ? Locals : arg(Locals);
        Locals =
            Base + ".set " + quote(F.Params[I].Name) + " (" + Vals[I] + ")";
    }
    while (inferBits(*F.Body)) {
    }
    VarSet Assigned;
    collectAssigned(*F.Body, Assigned);
    for (const std::string &V : Assigned)
        if (!Bits.count(V))
            fail(V + " is not an integer");
    if (!Error.empty())
        return {};

    Output Body = list(*F.Body, 0, S, Context());
    if (!Error.empty())
        return {};

    std::string R = fresh("r");
    Lines Out;
    for (const Lines &H : Helpers) {
        append(Out, H);
        Out.push_back("");
    }
    Out.push_back("def " + Name + ".low (c : Ctx)" + Params + " : M c " +
                  arg(retType()) + " := do");
    append(Out, Body.Low, 2);
    Out.push_back("");
    Out.push_back("theorem " + Name + ".sound {c : Ctx} {m m' : Machine}" +
                  Implicit + " {" + R + " : " + retType() + "}");
    Out.push_back("    (h : " + Name + ".low c" + Args + " m = some (" + R +
                  ", m')) :");
    Out.push_back("    Fn." + Name + ".Returns program c.L c.env [" +
                  llvm::join(Vals, ", ") + "] m " +
                  (RetBits ? "(some (.int " + R + "))" : "none") +
                  " (m.afterCall m') := by");
    Out.push_back("  refine Sound.returns (" + toRet() + ")");
    Out.push_back("    (l := " + Locals + ") rfl ?_ h");
    append(Out, Body.Proof, 2);
    return Out;
}

} // namespace

void printLowSpec(const Module &M, const LowSpecPrinterOptions &Options,
                  llvm::raw_ostream &OS) {
    OS << "-- Generated by spolean from " << M.SourceFile << ". Do not edit.\n";
    OS << "import Spolean.LowRules\n";
    OS << "import " << Options.CodeNamespace << "\n\n";
    OS << "namespace " << Options.Namespace << "\n";
    OS << "open Spolean " << Options.CodeNamespace << "\n\n";
    for (const Function &F : M.Functions) {
        if (F.IsPrimitive || F.IsDeclaration || !F.Body)
            continue;
        FunctionPrinter P(F);
        Lines Out = P.print();
        if (!P.Error.empty()) {
            OS << "-- " << identifier(F.Name) << ": " << P.Error << "\n\n";
            continue;
        }
        for (const std::string &L : Out)
            OS << L << "\n";
        OS << "\n";
    }
    OS << "end " << Options.Namespace << "\n";
}

} // namespace spolean
