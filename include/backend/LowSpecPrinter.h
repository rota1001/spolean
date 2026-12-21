#ifndef SPOLEAN_LOWSPECPRINTER_H
#define SPOLEAN_LOWSPECPRINTER_H

#include "Module.h"

#include <string>

namespace llvm {
class raw_ostream;
} // namespace llvm

namespace spolean {

struct LowSpecPrinterOptions {
    /// Lean namespace of the low specs, e.g. Actort.Low.Sched.
    std::string Namespace = "Generated.Low";
    /// Namespace of the code printed by printLean. It is also the name of the
    /// module that is imported.
    std::string CodeNamespace = "Generated";
};

/// Prints a low spec and its `Sound` proof for every function that has a
/// body and uses only what the low specs support so far.
void printLowSpec(const Module &M, const LowSpecPrinterOptions &Options,
                  llvm::raw_ostream &OS);

} // namespace spolean

#endif // SPOLEAN_LOWSPECPRINTER_H
