#ifndef SPOLEAN_LEANPRINTER_H
#define SPOLEAN_LEANPRINTER_H

#include "Module.h"

#include <string>

namespace llvm {
class raw_ostream;
} // namespace llvm

namespace spolean {

struct LeanPrinterOptions {
    /// Lean namespace of the generated definitions, e.g. Foo.Code.
    std::string Namespace = "Generated";
};

/// A Lean string literal.
std::string quote(const std::string &S);
/// A Lean identifier, even if \p Name is a keyword.
std::string identifier(const std::string &Name);

/// The constructor of `BinOp`.
const char *getName(BinaryOp Op);
/// A value of `Flags`.
std::string flags(const ArithFlags &F);
/// A value of `Ty`.
std::string printType(const Type &T);

void printLean(const Module &M, const LeanPrinterOptions &Options,
               llvm::raw_ostream &OS);

} // namespace spolean

#endif // SPOLEAN_LEANPRINTER_H
