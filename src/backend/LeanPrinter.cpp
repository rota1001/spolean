#include "backend/LeanPrinter.h"
#include "Support.h"

#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/ErrorHandling.h"
#include "llvm/Support/raw_ostream.h"

namespace spolean {

std::string quote(const std::string &S) {
    std::string Out = "\"";
    for (unsigned char C : S) {
        if (C == '"' || C == '\\') {
            Out += '\\';
            Out += static_cast<char>(C);
        } else if (C == '\n') {
            Out += "\\n";
        } else if (C < 0x20 || C >= 0x7f) {
            Out += "\\x";
            Out += llvm::hexdigit(C >> 4, true);
            Out += llvm::hexdigit(C & 0xf, true);
        } else {
            Out += static_cast<char>(C);
        }
    }
    return Out + "\"";
}

std::string identifier(const std::string &Name) { return "«" + Name + "»"; }

// Constructor names in lean/Spolean/Trusted/Syntax.lean.
const char *getName(BinaryOp Op) {
    switch (Op) {
    case BinaryOp::Add:
        return "add";
    case BinaryOp::Sub:
        return "sub";
    case BinaryOp::Mul:
        return "mul";
    case BinaryOp::UDiv:
        return "udiv";
    case BinaryOp::SDiv:
        return "sdiv";
    case BinaryOp::URem:
        return "urem";
    case BinaryOp::SRem:
        return "srem";
    case BinaryOp::Shl:
        return "shl";
    case BinaryOp::LShr:
        return "lshr";
    case BinaryOp::AShr:
        return "ashr";
    case BinaryOp::And:
        return "and";
    case BinaryOp::Or:
        return "or";
    case BinaryOp::Xor:
        return "xor";
    }
    llvm_unreachable("unknown binary operator");
}

std::string flags(const ArithFlags &F) {
    std::vector<std::string> Set;
    if (F.NUW)
        Set.push_back("nuw := true");
    if (F.NSW)
        Set.push_back("nsw := true");
    if (F.Exact)
        Set.push_back("exact := true");
    return Set.empty() ? "{}" : "{ " + llvm::join(Set, ", ") + " }";
}

namespace {

std::string boolean(bool B) { return B ? "true" : "false"; }

std::string integer(int64_t V) {
    std::string S = std::to_string(V);
    return V < 0 ? "(" + S + ")" : S;
}

std::string integer(const llvm::APInt &V) {
    bool Negative = V.getBitWidth() > 1 && V.isNegative();
    llvm::SmallString<32> S;
    V.toString(S, 10, Negative);
    return Negative ? "(" + S.str().str() + ")" : S.str().str();
}

template <typename T, typename Fn>
std::string list(const std::vector<T> &Items, Fn Print) {
    std::string S = "[";
    for (size_t I = 0; I < Items.size(); I++)
        S += (I ? ", " : "") + Print(Items[I]);
    return S + "]";
}

std::string type(const Type &T) {
    auto Element = [&] {
        return std::to_string(T.getCount()) + " " + type(*T.getElements()[0]);
    };
    switch (T.getKind()) {
    case Type::Kind::Void:
        return ".void";
    case Type::Kind::Int:
        return "(.int " + std::to_string(T.getBits()) + ")";
    case Type::Kind::Ptr:
        return ".ptr";
    case Type::Kind::Struct:
        return "(.struct " +
               list(T.getElements(),
                    [](const TypeRef &E) { return type(*E); }) +
               ")";
    case Type::Kind::Array:
        return "(.array " + Element() + ")";
    case Type::Kind::Vector:
        return "(.vector " + Element() + ")";
    case Type::Kind::Unsupported:
        return "(.unsupported " + quote(T.getDescription()) + ")";
    }
    llvm_unreachable("unknown type");
}

// Constructor names in lean/Spolean/Trusted/Syntax.lean.
const char *getName(Predicate Pred) {
    switch (Pred) {
    case Predicate::EQ:
        return "eq";
    case Predicate::NE:
        return "ne";
    case Predicate::UGT:
        return "ugt";
    case Predicate::UGE:
        return "uge";
    case Predicate::ULT:
        return "ult";
    case Predicate::ULE:
        return "ule";
    case Predicate::SGT:
        return "sgt";
    case Predicate::SGE:
        return "sge";
    case Predicate::SLT:
        return "slt";
    case Predicate::SLE:
        return "sle";
    }
    llvm_unreachable("unknown predicate");
}

const char *getName(CastOp Op) {
    switch (Op) {
    case CastOp::Trunc:
        return "trunc";
    case CastOp::ZExt:
        return "zext";
    case CastOp::SExt:
        return "sext";
    case CastOp::PtrToInt:
        return "ptrtoint";
    case CastOp::IntToPtr:
        return "inttoptr";
    case CastOp::BitCast:
        return "bitcast";
    }
    llvm_unreachable("unknown cast");
}

const char *getName(RmwOp Op) {
    switch (Op) {
    case RmwOp::Xchg:
        return "xchg";
    case RmwOp::Add:
        return "add";
    case RmwOp::Sub:
        return "sub";
    case RmwOp::And:
        return "and";
    case RmwOp::Nand:
        return "nand";
    case RmwOp::Or:
        return "or";
    case RmwOp::Xor:
        return "xor";
    case RmwOp::Max:
        return "max";
    case RmwOp::Min:
        return "min";
    case RmwOp::UMax:
        return "umax";
    case RmwOp::UMin:
        return "umin";
    }
    llvm_unreachable("unknown atomicrmw operator");
}

std::string expr(const Expr &E);

std::string exprs(const std::vector<ExprRef> &Es) {
    return list(Es, [](const ExprRef &E) { return expr(*E); });
}

std::string indices(const std::vector<unsigned> &Is) {
    return list(Is, [](unsigned I) { return std::to_string(I); });
}

std::string expr(const Expr &E) {
    return std::visit(
        Overloaded{
            [](const VarExpr &V) { return "(.var " + quote(V.Name) + ")"; },
            [](const IntExpr &I) {
                return "(.int " + std::to_string(I.Value.getBitWidth()) + " " +
                       integer(I.Value) + ")";
            },
            [](const NullExpr &) { return std::string(".null"); },
            [](const UndefExpr &U) { return "(.undef " + type(*U.Ty) + ")"; },
            [](const ZeroExpr &Z) { return "(.zero " + type(*Z.Ty) + ")"; },
            [](const GlobalExpr &G) { return "(.glob " + quote(G.Name) + ")"; },
            [](const AggregateExpr &A) {
                return "(.agg " + type(*A.Ty) + " " + exprs(A.Elements) + ")";
            },
            [](const BinaryExpr &B) {
                return std::string("(.bin .") + getName(B.Op) + " " +
                       flags(B.Flags) + " " + std::to_string(B.Bits) + " " +
                       expr(*B.LHS) + " " + expr(*B.RHS) + ")";
            },
            [](const ICmpExpr &C) {
                return std::string("(.icmp .") + getName(C.Pred) + " " +
                       type(*C.OperandTy) + " " + expr(*C.LHS) + " " +
                       expr(*C.RHS) + ")";
            },
            [](const CastExpr &C) {
                return std::string("(.cast .") + getName(C.Op) + " " +
                       type(*C.SrcTy) + " " + type(*C.DstTy) + " " +
                       expr(*C.Operand) + ")";
            },
            [](const SelectExpr &S) {
                return "(.select " + expr(*S.Cond) + " " + expr(*S.TrueValue) +
                       " " + expr(*S.FalseValue) + ")";
            },
            [](const GepExpr &G) {
                return "(.gep " + expr(*G.Base) + " " + integer(G.Offset) +
                       " " +
                       list(G.Indices,
                            [](const std::pair<ExprRef, int64_t> &I) {
                                return "(" + expr(*I.first) + ", " +
                                       integer(I.second) + ")";
                            }) +
                       ")";
            },
            [](const ExtractValueExpr &X) {
                return "(.extract " + expr(*X.Aggregate) + " " +
                       indices(X.Indices) + ")";
            },
            [](const InsertValueExpr &X) {
                return "(.insert " + expr(*X.Aggregate) + " " + expr(*X.Value) +
                       " " + indices(X.Indices) + ")";
            },
            [](const IntrinsicExpr &I) {
                return "(.intrinsic " + quote(I.Name) + " " +
                       type(*I.ResultTy) + " " + exprs(I.Args) + ")";
            },
            [](const UnsupportedExpr &U) {
                return "(.unsupported " + quote(U.Description) + ")";
            },
        },
        E.Value);
}

std::string optionalExpr(const ExprRef &E) {
    return E ? "(some " + expr(*E) + ")" : "none";
}

class Printer {
public:
    explicit Printer(llvm::raw_ostream &OS) : OS(OS) {}

    void module(const Module &M, const LeanPrinterOptions &Options);

private:
    void block(const Block &B, unsigned Indent);
    void stmt(const Stmt &S, unsigned Indent);
    void structLayout(const Struct &S);
    void function(const Function &F);
    void program(const Module &M);
    template <typename T, typename Fn>
    void listField(const char *Name, const std::vector<T> &Items, Fn Print);

    llvm::raw_ostream &OS;
};

void Printer::block(const Block &B, unsigned Indent) {
    if (B.empty()) {
        OS << "[]";
        return;
    }
    OS << "[\n";
    for (size_t I = 0; I < B.size(); I++) {
        OS.indent(Indent + 2);
        stmt(*B[I], Indent + 2);
        OS << (I + 1 < B.size() ? ",\n" : "\n");
    }
    OS.indent(Indent) << "]";
}

// No catch-all case: a new kind of statement must not be forgotten here.
void Printer::stmt(const Stmt &S, unsigned Indent) {
    std::visit(
        Overloaded{
            [&](const AssignStmt &A) {
                OS << ".assign " << quote(A.Dst) << " " << expr(*A.Value);
            },
            [&](const LoadStmt &L) {
                OS << ".load " << quote(L.Dst) << " " << type(*L.Ty) << " "
                   << expr(*L.Ptr) << " " << boolean(L.IsVolatile);
            },
            [&](const StoreStmt &St) {
                OS << ".store " << type(*St.Ty) << " " << expr(*St.Ptr) << " "
                   << expr(*St.Value) << " " << boolean(St.IsVolatile);
            },
            [&](const AllocaStmt &A) {
                OS << ".alloca " << quote(A.Dst) << " " << type(*A.Ty) << " "
                   << A.Size;
            },
            [&](const CallStmt &C) {
                OS << ".call "
                   << (C.Dst ? "(some " + quote(*C.Dst) + ")" : "none") << " "
                   << expr(*C.Callee) << " " << exprs(C.Args);
            },
            [&](const AtomicRmwStmt &A) {
                OS << ".atomicrmw " << quote(A.Dst) << " ." << getName(A.Op)
                   << " " << type(*A.Ty) << " " << expr(*A.Ptr) << " "
                   << expr(*A.Value);
            },
            [&](const CmpXchgStmt &C) {
                OS << ".cmpxchg " << quote(C.Dst) << " " << type(*C.Ty) << " "
                   << expr(*C.Ptr) << " " << expr(*C.Expected) << " "
                   << expr(*C.Desired);
            },
            [&](const FenceStmt &) { OS << ".fence"; },
            [&](const AssumeStmt &A) { OS << ".assume " << expr(*A.Cond); },
            [&](const IfStmt &If) {
                OS << ".ite " << expr(*If.Cond) << " ";
                block(If.Then, Indent);
                OS << " ";
                block(If.Else, Indent);
            },
            [&](const LoopStmt &L) {
                OS << ".loop ";
                block(L.Body, Indent);
            },
            [&](const BreakStmt &) { OS << ".brk"; },
            [&](const ContinueStmt &) { OS << ".cont"; },
            [&](const ReturnStmt &R) {
                OS << ".ret " << optionalExpr(R.Value);
            },
            [&](const UnreachableStmt &) { OS << ".unreachable"; },
            [&](const UnsupportedStmt &U) {
                OS << ".unsupported " << quote(U.Description);
            },
        },
        S.Value);
}

/// Byte offsets of the fields.
void Printer::structLayout(const Struct &S) {
    OS << "namespace " << identifier(S.Name) << "\n";
    OS << "def sizeof : Nat := " << S.Size << "\n";
    for (const StructField &F : S.Fields)
        OS << "def " << identifier(F.Name) << " : Nat := " << F.offset << "\n";
    OS << "end " << identifier(S.Name) << "\n\n";
}

std::string params(const Function &F) {
    return list(F.Params, [](const Param &P) {
        return "(" + quote(P.Name) + ", " + type(*P.Ty) + ")";
    });
}

std::string signature(const Function &F) {
    return "{ name := " + quote(F.Name) + ", params := " + params(F) +
           ", ret := " + type(*F.ReturnTy) + " }";
}

void Printer::function(const Function &F) {
    OS << "def " << identifier(F.Name) << " : Func where\n";
    OS << "  name := " << quote(F.Name) << "\n";
    OS << "  params := " << params(F) << "\n";
    OS << "  ret := " << type(*F.ReturnTy) << "\n";
    OS << "  body := ";
    block(*F.Body, 2);
    OS << "\n\n";
}

std::string global(const GlobalVar &G) {
    return "{ name := " + quote(G.Name) + ", ty := " + type(*G.Ty) +
           ", size := " + std::to_string(G.Size) +
           ", align := " + std::to_string(G.Align) +
           ", const := " + boolean(G.IsConstant) +
           ", init := " + optionalExpr(G.Init) + " }";
}

template <typename T, typename Fn>
void Printer::listField(const char *Name, const std::vector<T> &Items,
                        Fn Print) {
    OS << "  " << Name << " := [";
    for (size_t I = 0; I < Items.size(); I++)
        OS << (I ? ",\n    " : "\n    ") << Print(Items[I]);
    OS << "]\n";
}

void Printer::program(const Module &M) {
    // Every function ends up in exactly one of these lists.
    std::vector<const Function *> Funcs, Primitives, Externals, Failed;
    for (const Function &F : M.Functions) {
        if (F.IsPrimitive)
            Primitives.push_back(&F);
        else if (F.IsDeclaration)
            Externals.push_back(&F);
        else if (F.Body)
            Funcs.push_back(&F);
        else
            Failed.push_back(&F);
    }

    OS << "namespace Fn\n\n";
    for (const Function *F : Funcs)
        function(*F);
    OS << "end Fn\n\n";

    auto Signature = [](const Function *F) { return signature(*F); };
    OS << "def program : Program where\n";
    OS << "  ptrBits := " << M.PtrBits << "\n";
    listField("globals", M.Globals, global);
    listField("funcs", Funcs,
              [](const Function *F) { return "Fn." + identifier(F->Name); });
    listField("primitives", Primitives, Signature);
    listField("externals", Externals, Signature);
    listField("failed", Failed, [](const Function *F) {
        return "(" + quote(F->Name) + ", " + quote(F->Error) + ")";
    });
}

void Printer::module(const Module &M, const LeanPrinterOptions &Options) {
    OS << "-- Generated by spolean from " << M.SourceFile << ". Do not edit.\n";
    OS << "import Spolean.Trusted.Syntax\n\n";
    OS << "set_option maxRecDepth 4096\n\n";
    OS << "namespace " << Options.Namespace << "\n";
    OS << "open Spolean\n\n";

    if (!M.Structs.empty()) {
        OS << "/-! Struct layouts from debug info, in bytes. -/\n";
        OS << "namespace Layout\n\n";
        for (const Struct &S : M.Structs)
            structLayout(S);
        OS << "end Layout\n\n";
    }
    program(M);
    OS << "\nend " << Options.Namespace << "\n";
}

} // namespace

std::string printType(const Type &T) { return type(T); }

void printLean(const Module &M, const LeanPrinterOptions &Options,
               llvm::raw_ostream &OS) {
    Printer(OS).module(M, Options);
}

} // namespace spolean
