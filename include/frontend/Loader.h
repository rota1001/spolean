#ifndef SPOLEAN_LOADER_H
#define SPOLEAN_LOADER_H

#include "Module.h"

#include <set>
#include <string>

namespace llvm {
class Module;
};

namespace spolean {

struct LoaderOptions {
    /// Functions whose meaning is given by a Lean specification instead of
    /// their code.
    std::set<std::string> Primitives;
};

Module loadModule(const llvm::Module &M, const LoaderOptions &Options = {});

}; // namespace spolean

#endif // SPOLEAN_LOADER_H
