#ifndef SPOLEAN_FLOWGRAPH_H
#define SPOLEAN_FLOWGRAPH_H

#include "Module.h"
#include <set>
#include <string>
#include <vector>

namespace spolean {

/// A CFG whose edges carry code. Each rewrite rule of the structurizer folds
/// part of the graph into statements, until one node with no outgoing edge
/// remains; its body is the structured function.
class FlowGraph {
public:
    static constexpr int NoNode = -1;

    struct Edge {
        int To = NoNode;
        ExprRef Cond; // Null for an unconditional or "else" edge.
        Block Body;
    };

    struct Node {
        std::string Name;
        Block Body;
        std::vector<Edge> Succs;
        /// Heads of unfinished loops whose Break or Continue refers to
        /// this node. Such nodes must stay in place until the loop is built.
        std::set<int> LoopRefs;
        bool Alive = true;
    };

    struct PredRef {
        int From;
        size_t EdgeIndex;
    };

    struct SccInfo {
        std::vector<int> SccOf;     // Component id per node, -1 if dead.
        std::vector<int> PostOrder; // DFS finishing order from the entry.
    };

    explicit FlowGraph(const CfgFunction &F);

    int getEntry() const { return Entry; }

    Node &node(int N) { return Nodes[N]; }
    const Node &node(int N) const { return Nodes[N]; }
    Edge &edge(PredRef P) { return Nodes[P.From].Succs[P.EdgeIndex]; }

    int addNode(std::string Name, Block Body = {});
    void removeNode(int N) { Nodes[N].Alive = false; }
    std::vector<int> liveNodes() const;
    size_t size() const { return Nodes.size(); }

    std::vector<std::vector<PredRef>> computePredecessors() const;
    SccInfo computeSccs() const;

    std::string freshName(const std::string &Base) const;

    /// Total number of statements in live node and edge bodies.
    size_t countStatements() const;

    std::string toDot() const;

private:
    void
    addPhiCopies(Edge &E,
                 const std::vector<std::pair<std::string, ExprRef>> &Copies);
    void cutUnreachable();

    std::vector<Node> Nodes;
    unsigned PhiCnt = 0;
    int Entry = 0;
};

} // namespace spolean

#endif // SPOLEAN_FLOWGRAPH_H
