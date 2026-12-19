#ifndef SPOLEAN_STMT_H
#define SPOLEAN_STMT_H

#include "Expr.h"

#include <optional>

namespace spolean {

struct Stmt;
using StmtRef = std::shared_ptr<const Stmt>;
using Block = std::vector<StmtRef>;

/// Identifies, during structurization, the loop a Break or Continue leaves
/// and, for Break, the node control flow reaches afterwards.
struct LoopTag {
    static constexpr int None = -1;
    int Head = None;
    int Exit = None;
};

struct AssignStmt {
    std::string Dst;
    ExprRef Value;
};

struct LoadStmt {
    std::string Dst;
    TypeRef Ty;
    ExprRef Ptr;
    bool IsVolatile = false;
};

struct StoreStmt {
    TypeRef Ty;
    ExprRef Ptr;
    ExprRef Value;
    bool IsVolatile = false;
};

struct AllocaStmt {
    std::string Dst;
    TypeRef Ty;
    uint64_t Size;
};

/// A direct, indirect or primitive call. Inline assembly is turned into a
/// call to a named primitive by the loader.
struct CallStmt {
    std::optional<std::string> Dst;
    ExprRef Callee;
    std::vector<ExprRef> Args;
};

enum class RmwOp { Xchg, Add, Sub, And, Nand, Or, Xor, Max, Min, UMax, UMin };

struct AtomicRmwStmt {
    std::string Dst;
    RmwOp Op;
    TypeRef Ty;
    ExprRef Ptr;
    ExprRef Value;
};

struct CmpXchgStmt {
    std::string Dst;
    TypeRef Ty;
    ExprRef Ptr;
    ExprRef Expected;
    ExprRef Desired;
};

struct FenceStmt {};

/// llvm.assume: execution is undefined when the condition is false.
struct AssumeStmt {
    ExprRef Cond;
};

struct IfStmt {
    ExprRef Cond;
    Block Then;
    Block Else;
};

struct LoopStmt {
    Block Body;
};

struct BreakStmt {
    LoopTag Tag;
};

struct ContinueStmt {
    LoopTag Tag;
};

struct ReturnStmt {
    ExprRef Value; /// Null for void
};

struct UnreachableStmt {};

struct UnsupportedStmt {
    std::string Description;
};

struct Stmt {
    using Node =
        std::variant<AssignStmt, LoadStmt, StoreStmt, AllocaStmt, CallStmt,
                     AtomicRmwStmt, CmpXchgStmt, FenceStmt, AssumeStmt, IfStmt,
                     LoopStmt, BreakStmt, ContinueStmt, ReturnStmt,
                     UnreachableStmt, UnsupportedStmt>;
    Node Value;

    template <typename T> static StmtRef make(T Node) {
        return std::make_shared<const Stmt>(Stmt{std::move(Node)});
    }
    template <typename T> const T *getIf() const {
        return std::get_if<T>(&Value);
    }
};

const char *getName(RmwOp Op);

} // namespace spolean

#endif // SPOLEAN_STMT_H
