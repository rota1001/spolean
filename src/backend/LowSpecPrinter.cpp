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
bool isPtr(const TypeRef &T) { return T->getKind() == Type::Kind::Ptr; }

/// The type of a variable in the low spec.
std::string leanType(const TypeRef &T) {
    return isPtr(T) ? "Ptr" : "BitVec " + std::to_string(T->getBits());
}

/// The constructor of `Val` for a variable of type \p T.
std::string valCtor(const TypeRef &T) { return isPtr(T) ? ".ptr" : ".int"; }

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

/// `X.toInt`.
std::string toInt(const std::string &X) {
    return isIdent(X) ? X + ".toInt" : "BitVec.toInt " + arg(X);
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
std::string located(const std::string &Var, const TypeRef &T,
                    const std::string &Term) {
    return "l " + quote(Var) + " = some (" + valCtor(T) + " " + arg(Term) + ")";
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
                   [&](const GepExpr &G) {
                       collectUses(*G.Base, Out);
                       for (const auto &[I, Scale] : G.Indices)
                           collectUses(*I, Out);
                   },
                   // The other expressions make the low spec fail anyway.
                   [](const auto &) {},
               },
               E.Value);
}

/// The variables that a statement without control flow reads.
void stmtUses(const Stmt &S, VarSet &Out) {
    if (const auto *A = S.getIf<AssignStmt>())
        collectUses(*A->Value, Out);
    else if (const auto *A = S.getIf<AssumeStmt>())
        collectUses(*A->Cond, Out);
    else if (const auto *L = S.getIf<LoadStmt>())
        collectUses(*L->Ptr, Out);
    else if (const auto *St = S.getIf<StoreStmt>()) {
        collectUses(*St->Ptr, Out);
        collectUses(*St->Value, Out);
    } else if (const auto *C = S.getIf<CallStmt>()) {
        collectUses(*C->Callee, Out);
        for (const ExprRef &A : C->Args)
            collectUses(*A, Out);
    }
}

/// The variable that a statement without control flow assigns.
const std::string *stmtDst(const Stmt &S) {
    if (const auto *A = S.getIf<AssignStmt>())
        return &A->Dst;
    if (const auto *L = S.getIf<LoadStmt>())
        return &L->Dst;
    if (const auto *A = S.getIf<AllocaStmt>())
        return &A->Dst;
    if (const auto *C = S.getIf<CallStmt>(); C && C->Dst)
        return &*C->Dst;
    return nullptr;
}

/// Whether \p S is a statement without control flow.
bool isSimple(const Stmt &S) {
    return S.getIf<AssignStmt>() || S.getIf<AssumeStmt>() ||
           S.getIf<LoadStmt>() || S.getIf<StoreStmt>() ||
           S.getIf<AllocaStmt>() || S.getIf<CallStmt>();
}

VarSet loopHead(const LoopStmt &L, const VarSet &After);

/// The variables read before they are assigned when running B[From..] and
/// then, if it falls through, what needs \p Live.
VarSet liveBefore(const Block &B, size_t From, VarSet Live, const Exits &X) {
    for (size_t I = B.size(); I > From; I--) {
        const Stmt &S = *B[I - 1];
        if (isSimple(S)) {
            if (const std::string *D = stmtDst(S))
                Live.erase(*D);
            stmtUses(S, Live);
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
        if (const std::string *D = stmtDst(*S)) {
            Out.insert(*D);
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
        if (isSimple(*S)) {
            stmtUses(*S, Out);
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

/// Whether the variable that L[I] assigns is followed by copies of it and the
/// `ret` of one of them.
bool returnsRightAway(const Block &L, size_t I) {
    VarSet Copies{*stmtDst(*L[I])};
    for (size_t J = I + 1; J < L.size(); J++) {
        if (const auto *A = L[J]->getIf<AssignStmt>()) {
            const auto *V = A->Value->getIf<VarExpr>();
            if (V && Copies.count(V->Name)) {
                Copies.insert(A->Dst);
                continue;
            }
            if (!V && !A->Value->getIf<IntExpr>() &&
                !A->Value->getIf<NullExpr>())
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
    "true",   "false",   "sorry",   "this",    "Ptr",    "Block",  "Val",
    "Ty",     "loadInt", "loadPtr", "store",   "alloca", "call"};

/// The functions whose low specs are printed, by name.
using Specs = std::map<std::string, const Function *>;

class FunctionPrinter {
public:
    FunctionPrinter(const Function &F, const Specs &Callees, unsigned PtrBits)
        : F(F), Name(identifier(F.Name)), Callees(Callees),
          PtrBits(std::to_string(PtrBits)) {}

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
        return leanType(Types.at(Var));
    }
    std::string located(const std::string &Var, const std::string &Term) const {
        return spolean::located(Var, Types.at(Var), Term);
    }
    std::string tupleType(const std::vector<std::string> &Vars) const;
    std::string retType() const { return RetTy ? leanType(RetTy) : "Unit"; }
    std::string toRet() const {
        return RetTy ? "fun r => some (" + valCtor(RetTy) + " r)"
                     : "fun _ => none";
    }

    TypeRef typeOf(const Expr &E) const;
    bool inferTypes(const Block &B);

    Term term(const Expr &E, const Scope &S);
    Term operand(const Expr &E, const Scope &S);
    std::string values(const std::vector<std::string> &Vars, const Scope &S);

    /// Prints L[I..].
    Output list(const Block &L, size_t I, Scope S, const Context &C);
    void assign(const AssignStmt &A, bool Returns, Scope &S, Output &Out);
    void bind(const std::string &Dst, const std::string &Low,
              const std::string &Rule, bool Returns, Scope &S, Output &Out);
    void load(const LoadStmt &Ld, bool Returns, Scope &S, Output &Out);
    void store(const StoreStmt &St, const Scope &S, Output &Out);
    void call(const CallStmt &Call, bool Returns, Scope &S, Output &Out);
    void ifStmt(const IfStmt &If, const Block &L, size_t I, const Scope &S,
                const Context &C, Output &Out);
    void loopStmt(const LoopStmt &Lp, const Block &L, size_t I, const Scope &S,
                  const Context &C, Output &Out);
    void exit(const Stmt &St, const Scope &S, const Context &C, Output &Out);
    void end(const Scope &S, const Context &C, Output &Out);

    const Function &F;
    std::string Name;
    const Specs &Callees;
    std::string PtrBits;
    /// The return type, or null for `void`.
    TypeRef RetTy;
    /// Integers and pointers.
    std::map<std::string, TypeRef> Types;
    /// The variables that are read somewhere.
    VarSet Reads;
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

TypeRef FunctionPrinter::typeOf(const Expr &E) const {
    if (const auto *V = E.getIf<VarExpr>()) {
        auto It = Types.find(V->Name);
        return It == Types.end() ? nullptr : It->second;
    }
    if (const auto *I = E.getIf<IntExpr>())
        return Type::getInt(I->Value.getBitWidth());
    if (const auto *B = E.getIf<BinaryExpr>())
        return Type::getInt(B->Bits);
    if (E.getIf<ICmpExpr>())
        return Type::getInt(1);
    if (E.getIf<NullExpr>() || E.getIf<GlobalExpr>() || E.getIf<GepExpr>())
        return Type::getPtr();
    if (const auto *C = E.getIf<CastExpr>())
        return isInt(C->DstTy) || isPtr(C->DstTy) ? C->DstTy : nullptr;
    if (const auto *S = E.getIf<SelectExpr>()) {
        if (TypeRef T = typeOf(*S->TrueValue))
            return T;
        return typeOf(*S->FalseValue);
    }
    return nullptr;
}

/// Finds the type of more variables. Returns whether it found any.
bool FunctionPrinter::inferTypes(const Block &B) {
    bool Changed = false;
    for (const StmtRef &S : B) {
        if (const auto *If = S->getIf<IfStmt>()) {
            Changed |= inferTypes(If->Then);
            Changed |= inferTypes(If->Else);
            continue;
        }
        if (const auto *L = S->getIf<LoopStmt>()) {
            Changed |= inferTypes(L->Body);
            continue;
        }
        const std::string *D = stmtDst(*S);
        if (!D || Types.count(*D))
            continue;
        TypeRef T;
        if (const auto *A = S->getIf<AssignStmt>())
            T = typeOf(*A->Value);
        else if (const auto *L = S->getIf<LoadStmt>())
            T = L->Ty;
        else if (S->getIf<AllocaStmt>())
            T = Type::getPtr();
        else if (const auto *C = S->getIf<CallStmt>()) {
            const auto *G = C->Callee->getIf<GlobalExpr>();
            auto It = G ? Callees.find(G->Name) : Callees.end();
            if (It != Callees.end())
                T = It->second->ReturnTy;
        }
        if (!T || (!isInt(T) && !isPtr(T)))
            continue;
        Types[*D] = T;
        Changed = true;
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
            [&](const NullExpr &) { return Both("Ptr.null"); },
            [&](const GlobalExpr &G) {
                return Both("Ptr.addr (.glob " + quote(G.Name) + ") 0");
            },
            [&](const GepExpr &G) {
                // A constant offset from a global is always defined.
                const auto *Glob = G.Base->getIf<GlobalExpr>();
                if (Glob && G.Indices.empty() && G.Offset >= INT32_MIN &&
                    G.Offset <= INT32_MAX)
                    return Both("Ptr.addr (.glob " + quote(Glob->Name) + ") " +
                                (G.Offset < 0
                                     ? "(" + std::to_string(G.Offset) + ")"
                                     : std::to_string(G.Offset)));
                Term B = operand(*G.Base, S);
                std::vector<std::string> Low, Proof;
                if (G.Offset)
                    Low.push_back(G.Offset < 0
                                      ? "(" + std::to_string(G.Offset) + ")"
                                      : std::to_string(G.Offset));
                Proof = Low;
                for (const auto &[I, Scale] : G.Indices) {
                    Term T = operand(*I, S);
                    std::string K = " * " + arg(std::to_string(Scale));
                    Low.push_back(toInt(T.Low) + K);
                    Proof.push_back(toInt(T.Proof) + K);
                }
                auto Sum = [](const std::vector<std::string> &Parts) {
                    if (Parts.empty())
                        return std::string("0");
                    return arg(llvm::join(Parts, " + "));
                };
                std::string Add = "Ptr.add " + PtrBits + " ";
                return Term{Add + arg(B.Low) + " " + Sum(Low),
                            Add + arg(B.Proof) + " " + Sum(Proof), true};
            },
            [&](const BinaryExpr &B) {
                Term L = operand(*B.LHS, S), R = operand(*B.RHS, S);
                std::string Op = std::string("BinOp.") + getName(B.Op) +
                                 ".eval " + flags(B.Flags) + " ";
                return Term{Op + arg(L.Low) + " " + arg(R.Low),
                            Op + arg(L.Proof) + " " + arg(R.Proof), true};
            },
            [&](const ICmpExpr &C) {
                if (isPtr(C.OperandTy) && C.Pred != Predicate::EQ &&
                    C.Pred != Predicate::NE)
                    fail("ordering of pointers");
                else if (!isInt(C.OperandTy) && !isPtr(C.OperandTy))
                    fail("comparison of aggregates");
                Term L = operand(*C.LHS, S), R = operand(*C.RHS, S);
                return Term{compare(C.Pred, L.Low, R.Low),
                            compare(C.Pred, L.Proof, R.Proof)};
            },
            [&](const CastExpr &C) {
                if (C.Op == CastOp::BitCast && isPtr(C.SrcTy) && isPtr(C.DstTy))
                    return operand(*C.Operand, S);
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
                fail("aggregates");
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
        bool Returns = !C.InLoop && stmtDst(St) && returnsRightAway(L, I);
        if (const auto *A = St.getIf<AssignStmt>()) {
            assign(*A, Returns, S, Out);
            continue;
        }
        if (const auto *Ld = St.getIf<LoadStmt>()) {
            load(*Ld, Returns, S, Out);
            continue;
        }
        if (const auto *Sto = St.getIf<StoreStmt>()) {
            store(*Sto, S, Out);
            continue;
        }
        if (const auto *A = St.getIf<AllocaStmt>()) {
            bind(A->Dst,
                 "alloca " + PtrBits + " " + printType(*A->Ty) + " " +
                     std::to_string(A->Size),
                 "Sound.alloca", Returns, S, Out);
            continue;
        }
        if (const auto *Call = St.getIf<CallStmt>()) {
            call(*Call, Returns, S, Out);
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
    std::string Ctor = valCtor(Types.at(A.Dst));
    if (T.Partial) {
        std::string N = fresh(A.Dst);
        Out.Low.push_back("let " + N + " ← " + T.Low);
        Out.Proof.push_back(
            std::string("refine Sound.") +
            (Returns ? "assignOptRet" : "assignOpt") + " (toVal := " + Ctor +
            ") (fun _ h => by low_eval at h) fun " + N + " => ?_");
        S[A.Dst] = {N, N};
        return;
    }
    Out.Proof.push_back("refine Sound.assign (v := " + Ctor + " " +
                        arg(T.Proof) + ") (by low_eval) ?_");
    // A copy needs no name of its own.
    if (A.Value->getIf<VarExpr>() || A.Value->getIf<IntExpr>() ||
        A.Value->getIf<NullExpr>()) {
        S[A.Dst] = {T.Low, T.Proof};
        return;
    }
    std::string N = fresh(A.Dst);
    Out.Low.push_back("let " + N + " := " + T.Low);
    S[A.Dst] = {N, T.Proof};
}

/// `let Dst ← Low`, proved by `Rule` that takes the rest as a function.
void FunctionPrinter::bind(const std::string &Dst, const std::string &Low,
                           const std::string &Rule, bool Returns, Scope &S,
                           Output &Out) {
    std::string N = Reads.count(Dst) ? fresh(Dst) : "_";
    Out.Low.push_back("let " + N + " ← " + Low);
    if (Returns)
        Out.Proof.push_back("refine Sound.bind_pure ?_");
    Out.Proof.push_back("refine " + Rule + " fun " + N + " => ?_");
    S[Dst] = {N, N};
}

void FunctionPrinter::load(const LoadStmt &Ld, bool Returns, Scope &S,
                           Output &Out) {
    if (Ld.IsVolatile)
        fail("volatile load");
    Term P = operand(*Ld.Ptr, S);
    if (isPtr(Ld.Ty)) {
        bind(Ld.Dst, "loadPtr " + arg(P.Low), "Sound.loadPtr (by low_eval)",
             Returns, S, Out);
        return;
    }
    bind(Ld.Dst,
         "loadInt " + std::to_string(Ld.Ty->getBits()) + " " + arg(P.Low),
         "Sound.loadInt (by low_eval)", Returns, S, Out);
}

void FunctionPrinter::store(const StoreStmt &St, const Scope &S, Output &Out) {
    if (St.IsVolatile)
        fail("volatile store");
    if (!isInt(St.Ty) && !isPtr(St.Ty))
        fail("store of an aggregate");
    Term P = operand(*St.Ptr, S), V = operand(*St.Value, S);
    Out.Low.push_back("store (" + valCtor(St.Ty) + " " + arg(V.Low) + ") " +
                      arg(P.Low));
    Out.Proof.push_back(
        "refine Sound.store (by low_eval) (by low_eval) rfl ?_");
}

/// A call of a function with a low spec; its theorem `sound` proves it.
void FunctionPrinter::call(const CallStmt &Call, bool Returns, Scope &S,
                           Output &Out) {
    const auto *G = Call.Callee->getIf<GlobalExpr>();
    if (!G) {
        fail("indirect call");
        return;
    }
    auto It = Callees.find(G->Name);
    if (It == Callees.end()) {
        fail("call of " + G->Name + ", which has no low spec");
        return;
    }
    std::string Callee = identifier(G->Name);
    std::string X = "call (" + Callee + ".low c";
    for (const ExprRef &A : Call.Args)
        X += " " + arg(operand(*A, S).Low);
    X += ")";
    std::string Args = quote(G->Name) + " (fun _ _ _ h => " + Callee +
                       ".sound h) (by low_eval) rfl (by low_eval)";
    if (Call.Dst) {
        bind(*Call.Dst, X,
             "Sound.call (toVal := " + valCtor(It->second->ReturnTy) + ") " +
                 Args,
             Returns, S, Out);
        return;
    }
    Out.Low.push_back("let _ ← " + X);
    Out.Proof.push_back("refine Sound.callDrop " + Args + " fun _ => ?_");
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
    if (isInt(F.ReturnTy) || isPtr(F.ReturnTy))
        RetTy = F.ReturnTy;
    else if (F.ReturnTy->getKind() != Type::Kind::Void)
        fail("the return type is not an integer or a pointer");

    Scope S;
    std::string Params, Implicit, Args, Locals = "Locals.empty";
    std::vector<std::string> Vals;
    for (const Param &P : F.Params) {
        if (!isInt(P.Ty) && !isPtr(P.Ty)) {
            fail("the parameter " + P.Name + " is not an integer or a pointer");
            continue;
        }
        Types[P.Name] = P.Ty;
        std::string N = fresh(P.Name);
        S[P.Name] = {N, N};
        Params += " (" + N + " : " + type(P.Name) + ")";
        Implicit += " {" + N + " : " + type(P.Name) + "}";
        Args += " " + N;
        Vals.push_back(valCtor(P.Ty) + " " + N);
    }
    // `Locals.ofArgs` sets the first parameter last.
    for (size_t I = F.Params.size(); I-- > 0;) {
        if (!Error.empty())
            break;
        std::string Base = I + 1 == F.Params.size() ? Locals : arg(Locals);
        Locals =
            Base + ".set " + quote(F.Params[I].Name) + " (" + Vals[I] + ")";
    }
    while (inferTypes(*F.Body)) {
    }
    collectReads(*F.Body, Reads);
    VarSet Assigned;
    collectAssigned(*F.Body, Assigned);
    for (const std::string &V : Assigned)
        if (!Types.count(V))
            fail(V + " is not an integer or a pointer");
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
    Out.push_back(
        "    Fn." + Name + ".Returns program c.L c.env [" +
        llvm::join(Vals, ", ") + "] m " +
        (RetTy ? "(some (" + valCtor(RetTy) + " " + R + "))" : "none") +
        " (m.afterCall m') := by");
    Out.push_back("  refine Sound.returns (" + toRet() + ")");
    Out.push_back("    (l := " + Locals + ") rfl ?_ h");
    append(Out, Body.Proof, 2);
    return Out;
}

/// The functions that \p B calls by name.
void collectCallees(const Block &B, VarSet &Out) {
    for (const StmtRef &S : B) {
        if (const auto *C = S->getIf<CallStmt>()) {
            if (const auto *G = C->Callee->getIf<GlobalExpr>())
                Out.insert(G->Name);
        } else if (const auto *If = S->getIf<IfStmt>()) {
            collectCallees(If->Then, Out);
            collectCallees(If->Else, Out);
        } else if (const auto *L = S->getIf<LoopStmt>()) {
            collectCallees(L->Body, Out);
        }
    }
}

} // namespace

void printLowSpec(const Module &M, const LowSpecPrinterOptions &Options,
                  llvm::raw_ostream &OS) {
    OS << "-- Generated by spolean from " << M.SourceFile << ". Do not edit.\n";
    OS << "import Spolean.LowRules\n";
    OS << "import " << Options.CodeNamespace << "\n\n";
    OS << "namespace " << Options.Namespace << "\n";
    OS << "open Spolean " << Options.CodeNamespace << "\n\n";
    // The low specs use the width of pointers instead of `program.ptrBits`.
    OS << "@[simp] theorem program_ptrBits : program.ptrBits = " << M.PtrBits
       << " := rfl\n\n";

    // A caller comes after its callees.
    std::vector<const Function *> Todo;
    VarSet WithBody;
    for (const Function &F : M.Functions) {
        if (F.IsPrimitive || F.IsDeclaration || !F.Body)
            continue;
        Todo.push_back(&F);
        WithBody.insert(F.Name);
    }
    Specs Printed;
    VarSet Done;
    while (!Todo.empty()) {
        std::vector<const Function *> Later;
        for (const Function *F : Todo) {
            VarSet Callees;
            collectCallees(*F->Body, Callees);
            bool Ready = llvm::all_of(Callees, [&](const std::string &C) {
                return !WithBody.count(C) || Done.count(C);
            });
            if (!Ready) {
                Later.push_back(F);
                continue;
            }
            Done.insert(F->Name);
            FunctionPrinter P(*F, Printed, M.PtrBits);
            Lines Out = P.print();
            if (!P.Error.empty()) {
                OS << "-- " << identifier(F->Name) << ": " << P.Error << "\n\n";
                continue;
            }
            Printed[F->Name] = F;
            for (const std::string &L : Out)
                OS << L << "\n";
            OS << "\n";
        }
        if (Later.size() == Todo.size()) {
            for (const Function *F : Later)
                OS << "-- " << identifier(F->Name) << ": recursion\n\n";
            break;
        }
        Todo = std::move(Later);
    }
    OS << "end " << Options.Namespace << "\n";
}

} // namespace spolean
