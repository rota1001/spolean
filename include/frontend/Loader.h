#ifndef SPOLEAN_LOADER_H
#define SPOLEAN_LOADER_H

#include "Module.h"

namespace llvm {
class Module;
};

namespace spolean {

Module loadModule(const llvm::Module &M);

}; // namespace spolean

#endif // SPOLEAN_LOADER_H
