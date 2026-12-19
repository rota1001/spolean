#ifndef SPOLEAN_MODULE_H
#define SPOLEAN_MODULE_H

#include <cstdint>
#include <optional>
#include <string>
#include <variant>
#include <vector>

#include "Expr.h"
#include "Stmt.h"
#include "Type.h"

namespace spolean {

struct Phi {
    std::string Dst;
    // {predecessor block index,  incoming value}
    std::vector<std::pair<unsigned, ExprRef>> Incoming;
};

struct ExitTerm {};

struct BranchTerm {
    unsigned Succ;
};

struct CondBranchTerm {
    ExprRef Cond;
    unsigned TrueSucc;
    unsigned FalseSucc;
};

struct SwitchTerm {
    ExprRef Cond;
    unsigned Default;
    std::vector<std::pair<llvm::APInt, unsigned>> Cases;
};

using Terminator =
    std::variant<ExitTerm, BranchTerm, CondBranchTerm, SwitchTerm>;

struct CfgBlock {
    std::string Name;
    std::vector<Phi> Phis;
    Block Body;
    Terminator Term;
};

struct CfgFunction {
    std::vector<CfgBlock> Blocks;
};

struct StructField {
    std::string Name;
    uint64_t offset = 0;
    uint64_t Size = 0;
};

struct Struct {
    std::string Name;
    uint64_t Size = 0;
    std::vector<StructField> Fields;
};

struct GlobalVar {
    std::string Name;
    TypeRef Ty;
    bool IsConstant = false;
    uint64_t Size = 0;
    uint64_t Align = 0;
    ExprRef Init;
};

struct Param {
    std::string Name;
    TypeRef Ty;
};

struct Function {
    std::string Name;
    TypeRef ReturnTy;
    std::vector<Param> Params;
    bool IsDeclaration = false;
    /// Specified in Lean; see LoaderOptions::Primitives.
    bool IsPrimitive = false;
    std::optional<CfgFunction> Cfg;
    std::optional<Block> Body;
    /// Why Cfg could not be turned into Body.
    std::string Error;
};

struct Module {
    std::string SourceFile;
    /// Width of a pointer on the target.
    unsigned PtrBits = 0;
    std::vector<Struct> Structs;
    std::vector<GlobalVar> Globals;
    std::vector<Function> Functions;
};

} // namespace spolean

#endif // SPOLEAN_MODULE_H
