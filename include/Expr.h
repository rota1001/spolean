#ifndef SPOLEAN_EXPR_H
#define SPOLEAN_EXPR_H

#include "Type.h"
#include "llvm/ADT/APInt.h"
#include <cstdint>
#include <memory>
#include <set>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace spolean {

struct Expr;
using ExprRef = std::shared_ptr<const Expr>;

enum class BinaryOp {
    Add,
    Sub,
    Mul,
    UDiv,
    SDiv,
    URem,
    SRem,
    Shl,
    LShr,
    AShr,
    And,
    Or,
    Xor
};

enum class Predicate { EQ, NE, UGT, UGE, ULT, ULE, SGT, SGE, SLT, SLE };

enum class CastOp { Trunc, ZExt, SExt, PtrToInt, IntToPtr, BitCast };

/// Poison-generating flags. An operation whose flag is violated is undefined
/// in the Lean semantics, mirroring LLVM poison conservatively.
struct ArithFlags {
    bool NUW = false;
    bool NSW = false;
    bool Exact = false;
};

/// A local variable: an SSA value, an argument, or a flag introduced by the
/// structurizer.
struct VarExpr {
    std::string Name;
};

struct IntExpr {
    llvm::APInt Value;
};

struct NullExpr {};

/// undef and poison, both are opaque in the Lean semantics.
struct UndefExpr {
    TypeRef Ty;
};

/// zeroinitializer
struct ZeroExpr {
    TypeRef Ty;
};

/// Address of a global variable or function.
struct GlobalExpr {
    std::string Name;
};

struct AggregateExpr {
    TypeRef Ty;
    std::vector<ExprRef> Elements;
};

struct BinaryExpr {
    BinaryOp Op;
    ArithFlags Flags;
    unsigned Bits;
    ExprRef LHS;
    ExprRef RHS;
};

struct ICmpExpr {
    Predicate Pred;
    TypeRef OperandTy;
    ExprRef LHS;
    ExprRef RHS;
};

struct CastExpr {
    CastOp Op;
    TypeRef SrcTy;
    TypeRef DstTy;
    ExprRef Operand;
};

struct SelectExpr {
    ExprRef Cond;
    ExprRef TrueValue;
    ExprRef FalseValue;
};

/// Address arithmetic lowered with the target data layout:
/// Base + Offset + sum(Index_i * Scale_i).
struct GepExpr {
    ExprRef Base;
    int64_t Offset;
    std::vector<std::pair<ExprRef, int64_t>> Indices;
};

struct ExtractValueExpr {
    ExprRef Aggregate;
    std::vector<unsigned> Indices;
};

struct InsertValueExpr {
    ExprRef Aggregate;
    ExprRef Value;
    std::vector<unsigned> Indices;
};

/// A side-effect free intrinsic such as `llvm.umin.i32`. The name is the
/// intrinsic base name without type suffixes, e.g. `umin`.
struct IntrinsicExpr {
    std::string Name;
    TypeRef ResultTy;
    std::vector<ExprRef> Args;
};

/// A construct the frontend cannot model, kept so that output stays total.
struct UnsupportedExpr {
    std::string Description;
};

struct Expr {
    using Node = std::variant<VarExpr, IntExpr, NullExpr, UndefExpr, ZeroExpr,
                              GlobalExpr, AggregateExpr, BinaryExpr, ICmpExpr,
                              CastExpr, SelectExpr, GepExpr, ExtractValueExpr,
                              InsertValueExpr, IntrinsicExpr, UnsupportedExpr>;
    Node Value;

    template <typename T> static ExprRef make(T Node) {
        return std::make_shared<const Expr>(Expr{std::move(Node)});
    }
    template <typename T> const T *getIf() const {
        return std::get_if<T>(&Value);
    }
};

const char *getName(BinaryOp Op);
const char *getName(Predicate Pred);
const char *getName(CastOp Op);

/// Returns true if E reads the local variable Name.
bool readsVariable(const Expr &E, const std::string &Name);

/// Adds the local variables read by E to Out.
void collectVariables(const Expr &E, std::set<std::string> &Out);

} // namespace spolean

#endif // SPOLEAN_EXPR_H
