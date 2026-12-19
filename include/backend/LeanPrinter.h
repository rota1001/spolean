#ifndef SPOLEAN_LEANPRINTER_H
#define SPOLEAN_LEANPRINTER_H

#include "Module.h"

#include <string>

namespace llvm {
class raw_ostream;
} // namespace llvm

namespace spolean {

struct LeanPrinterOptions {
    /// Lean namespace of the generated definitions, e.g. Actort.Code.Sched.
    std::string Namespace = "Generated";
};

void printLean(const Module &M, const LeanPrinterOptions &Options,
               llvm::raw_ostream &OS);

} // namespace spolean

#endif // SPOLEAN_LEANPRINTER_H
