#ifndef SPOLEAN_STRUCTURIZER_H
#define SPOLEAN_STRUCTURIZER_H

// Recovers if / loop / break / continue structure from a CFG by repeatedly
// applying local rewrite rules to a FlowGraph (in priority order):
//
//   1. EliminateLeaf       fold a node without successors into its only
//                          incoming edge.
//   2. EliminateBridge     fold a node with one in- and one out-edge into a
//                          single edge.
//   3. MergeBranches       turn the out-edges of a node that all meet at the
//                          same successor (or all end) into nested ifs.
//   4. DestructLoop        cut a single-entry, single-exit SCC: back edges
//                          become `continue`, exit edges `break`.
//   5. DestructNestedLoop  the same for an inner loop that still contains a
//                          break/continue of an enclosing loop; those leave
//                          the inner loop through flags tested afterwards.
//   6. ConstructLoop       wrap a fully cut loop head into `loop { ... }`.
//   7. DuplicateNode       copy a small join node into each predecessor.
//   8. DuplicateLoop       copy a multi-entry SCC once per extra entry, so
//                          that irreducible loops become reducible.

#include "Module.h"
#include "llvm/Support/Error.h"

namespace llvm {
class raw_ostream;
} // namespace llvm

namespace spolean {

struct StructurizerOptions {
    size_t MaxStatements = 100000;
    /// If set, every rule application is logged here.
    llvm::raw_ostream *Trace = nullptr;
};

llvm::Expected<Block> structurize(const CfgFunction &F,
                                  const StructurizerOptions &Options = {});

} // namespace spolean

#endif // SPOLEAN_STRUCTURIZER_H
