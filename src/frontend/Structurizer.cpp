#include "frontend/Structurizer.h"
#include "frontend/FlowGraph.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/Support/raw_ostream.h"

#include <algorithm>
#include <cassert>
#include <map>
#include <optional>

namespace spolean {

namespace {

using Edge = FlowGraph::Edge;
using PredRef = FlowGraph::PredRef;
constexpr int NoNode = FlowGraph::NoNode;

bool isLoopExit(const Stmt &S) {
    return S.getIf<BreakStmt>() || S.getIf<ContinueStmt>();
}

LoopTag tagOf(const Stmt &S) {
    if (const auto *B = S.getIf<BreakStmt>())
        return B->Tag;
    return S.getIf<ContinueStmt>()->Tag;
}

void collectExits(const Block &B, std::vector<const Stmt *> &Out) {
    for (const StmtRef &S : B) {
        if (isLoopExit(*S)) {
            Out.push_back(S.get());
        } else if (const auto *If = S->getIf<IfStmt>()) {
            collectExits(If->Then, Out);
            collectExits(If->Else, Out);
        }
    }
}

void append(Block &To, const Block &From) {
    To.insert(To.end(), From.begin(), From.end());
}

ExprRef boolConstant(bool Value) {
    return Expr::make(IntExpr{llvm::APInt(1, Value ? 1 : 0)});
}

class Structurizer {
public:
    Structurizer(const CfgFunction &F, const StructurizerOptions &Options)
        : G(F), Options(Options) {}

    llvm::Expected<Block> run();

private:
    /// An SCC viewed as a loop.
    struct LoopInfo {
        int Scc = -1;
        std::vector<int> Nodes;
        int Head = NoNode;
        int Exit = NoNode;
        /// Unresolved Break/Continue statements of enclosing loops.
        std::vector<const Stmt *> OuterExits;
    };

    using Rule = bool (Structurizer::*)(int);
    struct NamedRule {
        const char *Name;
        Rule Apply;
    };

    void refresh();
    bool hasSelfLoop(int N) const;
    bool hasPredFrom(int N, int From) const;
    bool inScc(int N, int Scc) const {
        return N != NoNode && Sccs.SccOf[N] == Scc;
    }
    /// Members of the SCC of \p N if it is a cycle.
    std::optional<std::vector<int>> sccNodes(int N) const;
    std::optional<LoopInfo> analyzeLoop(int N) const;

    bool eliminateLeaf(int N);
    bool eliminateBridge(int N);
    bool mergeBranches(int N);
    bool destructLoop(int N);
    bool destructNestedLoop(int N);
    Block rewriteLoopExits(const Block &B, int Scc, int Head, int Succ,
                           const std::string &BreakFlag,
                           const std::string &ContFlag) const;
    bool constructLoop(int N);
    bool duplicateNode(int N);
    bool duplicateLoop(int N);

    FlowGraph G;
    const StructurizerOptions &Options;
    std::vector<std::vector<PredRef>> Preds;
    FlowGraph::SccInfo Sccs;
    unsigned NextFlag = 0;
};

void Structurizer::refresh() {
    Preds = G.computePredecessors();
    Sccs = G.computeSccs();
}

bool Structurizer::hasSelfLoop(int N) const {
    for (const Edge &E : G.node(N).Succs)
        if (E.To == N)
            return true;
    return false;
}

bool Structurizer::hasPredFrom(int N, int From) const {
    for (const PredRef &P : Preds[N])
        if (P.From == From)
            return true;
    return false;
}

std::optional<std::vector<int>> Structurizer::sccNodes(int N) const {
    int Scc = Sccs.SccOf[N];
    std::vector<int> Nodes;
    for (int M : G.liveNodes())
        if (Sccs.SccOf[M] == Scc)
            Nodes.push_back(M);
    // The LLVM specifies that the entry block to function must not have
    // predecessors It will not be seen as a SCC
    if (Nodes.size() == 1 && !hasSelfLoop(N))
        return std::nullopt;
    return Nodes;
}

std::optional<Structurizer::LoopInfo> Structurizer::analyzeLoop(int N) const {
    std::optional<std::vector<int>> Nodes = sccNodes(N);
    if (!Nodes)
        return std::nullopt;

    LoopInfo Loop;
    Loop.Scc = Sccs.SccOf[N];
    Loop.Nodes = *Nodes;
    for (int M : Loop.Nodes) {
        bool FromOutside = false;
        for (const PredRef &P : Preds[M]) {
            if (!inScc(P.From, Loop.Scc)) {
                FromOutside = true;
                break;
            }
        }
        if (FromOutside) {
            if (Loop.Head != NoNode)
                return std::nullopt; // Several entries
            Loop.Head = M;
        }
        for (const Edge &E : G.node(M).Succs) {
            if (E.To == NoNode || inScc(E.To, Loop.Scc))
                continue;
            if (Loop.Exit != NoNode && Loop.Exit != E.To)
                return std::nullopt; // Several exits
            Loop.Exit = E.To;
        }
    }
    if (Loop.Head == NoNode)
        return std::nullopt;

    std::vector<const Stmt *> Exits;
    for (int M : Loop.Nodes) {
        collectExits(G.node(M).Body, Exits);
        for (const Edge &E : G.node(M).Succs)
            collectExits(E.Body, Exits);
    }
    for (const Stmt *S : Exits)
        if (!inScc(tagOf(*S).Head, Loop.Scc))
            Loop.OuterExits.push_back(S);
    return Loop;
}

bool Structurizer::eliminateLeaf(int N) {
    auto &Node = G.node(N);
    if (!Node.Succs.empty() || Preds[N].size() != 1 || !Node.LoopRefs.empty())
        return false;
    Edge &In = G.edge(Preds[N][0]);
    append(In.Body, Node.Body);
    In.To = NoNode;
    G.removeNode(N);
    return true;
}

bool Structurizer::eliminateBridge(int N) {
    auto &Node = G.node(N);
    if (Node.Succs.size() != 1 || Preds[N].size() != 1 ||
        !Node.LoopRefs.empty() || Preds[N][0].From == N)
        return false;
    const Edge &Out = Node.Succs[0];
    Edge &In = G.edge(Preds[N][0]);
    append(In.Body, Node.Body);
    append(In.Body, Out.Body);
    In.To = Out.To;
    G.removeNode(N);
    return true;
}

bool Structurizer::mergeBranches(int N) {
    auto &Node = G.node(N);
    if (Node.Succs.empty())
        return false;
    int Join = NoNode;
    for (const Edge &E : Node.Succs) {
        if (E.To == NoNode)
            continue;
        if (Join != NoNode && Join != E.To)
            return false;
        Join = E.To;
    }
    if (Join != NoNode && Node.Succs.size() < 2)
        return false;

    // Conditional edges are tested in order; the unconditional one is the
    // final else branch.
    std::vector<Edge> Succs = std::move(Node.Succs);
    std::stable_partition(Succs.begin(), Succs.end(),
                          [](const Edge &E) { return E.Cond != nullptr; });
    assert(!Succs.back().Cond && "branching node without a default edge");
    Block Folded = Succs.back().Body;
    for (size_t I = Succs.size() - 1; I-- > 0;)
        Folded =
            Block{Stmt::make(IfStmt{Succs[I].Cond, Succs[I].Body, Folded})};
    append(Node.Body, Folded);

    Node.Succs.clear();
    if (Join != NoNode)
        Node.Succs.push_back({Join, nullptr, {}});
    return true;
}

bool Structurizer::destructLoop(int N) {
    std::optional<LoopInfo> Loop = analyzeLoop(N);
    if (!Loop || !Loop->OuterExits.empty())
        return false;

    const int Head = Loop->Head;
    const int Exit = Loop->Exit;
    bool HasBreak = false;
    for (int M : Loop->Nodes) {
        for (Edge &E : G.node(M).Succs) {
            if (E.To == Head) {
                E.Body.push_back(Stmt::make(ContinueStmt{{Head, NoNode}}));
                E.To = NoNode;
            } else if (Exit != NoNode && E.To == Exit) {
                E.Body.push_back(Stmt::make(BreakStmt{{Head, Exit}}));
                E.To = NoNode;
                HasBreak = true;
            }
        }
    }
    G.node(Head).LoopRefs.insert(Head);
    if (HasBreak)
        G.node(Exit).LoopRefs.insert(Head);
    return true;
}

Block Structurizer::rewriteLoopExits(const Block &B, int Scc, int Head,
                                     int Succ, const std::string &BreakFlag,
                                     const std::string &ContFlag) const {
    Block Out;
    for (const StmtRef &S : B) {
        if (isLoopExit(*S) && !inScc(tagOf(*S).Head, Scc)) {
            const std::string &Flag =
                S->getIf<BreakStmt>() ? BreakFlag : ContFlag;
            Out.push_back(Stmt::make(AssignStmt{Flag, boolConstant(true)}));
            Out.push_back(Stmt::make(BreakStmt{{Head, Succ}}));
            continue;
        }
        if (const auto *If = S->getIf<IfStmt>()) {
            Out.push_back(
                Stmt::make(IfStmt{If->Cond,
                                  rewriteLoopExits(If->Then, Scc, Head, Succ,
                                                   BreakFlag, ContFlag),
                                  rewriteLoopExits(If->Else, Scc, Head, Succ,
                                                   BreakFlag, ContFlag)}));
            continue;
        }
        Out.push_back(S);
    }
    return Out;
}

bool Structurizer::destructNestedLoop(int N) {
    std::optional<LoopInfo> Loop = analyzeLoop(N);
    if (!Loop || Loop->OuterExits.empty())
        return false;

    // All escaping exits must target one enclosing loop, and its breaks must
    // agree on where they go.
    const int Outer = tagOf(*Loop->OuterExits.front()).Head;
    int OuterExit = NoNode;
    bool HasOuterBreak = false;
    bool HasOuterContinue = false;
    for (const Stmt *S : Loop->OuterExits) {
        LoopTag Tag = tagOf(*S);
        if (Tag.Head != Outer)
            return false;
        if (!S->getIf<BreakStmt>()) {
            HasOuterContinue = true;
            continue;
        }
        if (HasOuterBreak && Tag.Exit != OuterExit)
            return false;
        OuterExit = Tag.Exit;
        HasOuterBreak = true;
    }

    const int Head = Loop->Head;
    const int Exit = Loop->Exit;
    const std::string HeadName = G.node(Head).Name;
    const unsigned Id = NextFlag++;
    const std::string ContFlag = "__spl.cont." + std::to_string(Id);
    const std::string BreakFlag = "__spl.brk." + std::to_string(Id);

    // Clear the flags, then enter the loop.
    Block PrepBody;
    if (HasOuterContinue)
        PrepBody.push_back(
            Stmt::make(AssignStmt{ContFlag, boolConstant(false)}));
    if (HasOuterBreak)
        PrepBody.push_back(
            Stmt::make(AssignStmt{BreakFlag, boolConstant(false)}));
    int Prep = G.addNode(G.freshName(HeadName + ".prep"), std::move(PrepBody));
    G.node(Prep).Succs.push_back({Head, nullptr, {}});
    for (const PredRef &P : Preds[Head])
        if (!inScc(P.From, Loop->Scc))
            G.edge(P).To = Prep;

    // Forward an escaping exit to the enclosing loop.
    Block Forward;
    if (HasOuterBreak)
        Forward.push_back(
            Stmt::make(IfStmt{Expr::make(VarExpr{BreakFlag}),
                              {Stmt::make(BreakStmt{{Outer, OuterExit}})},
                              {}}));
    if (HasOuterContinue)
        Forward = {
            Stmt::make(IfStmt{Expr::make(VarExpr{ContFlag}),
                              {Stmt::make(ContinueStmt{{Outer, NoNode}})},
                              Forward})};
    int Succ = G.addNode(G.freshName(HeadName + ".succ"), std::move(Forward));
    G.node(Succ).LoopRefs.insert(Head);
    if (Exit != NoNode)
        G.node(Succ).Succs.push_back({Exit, nullptr, {}});

    // Escaping exits set their flag and leave the inner loop.
    for (int M : Loop->Nodes) {
        auto &Node = G.node(M);
        Node.Body = rewriteLoopExits(Node.Body, Loop->Scc, Head, Succ,
                                     BreakFlag, ContFlag);
        for (Edge &E : Node.Succs) {
            E.Body = rewriteLoopExits(E.Body, Loop->Scc, Head, Succ, BreakFlag,
                                      ContFlag);
            if (E.To == Head) {
                E.Body.push_back(Stmt::make(ContinueStmt{{Head, NoNode}}));
                E.To = NoNode;
            } else if (Exit != NoNode && E.To == Exit) {
                E.Body.push_back(Stmt::make(BreakStmt{{Head, Succ}}));
                E.To = NoNode;
            }
        }
    }
    G.node(Head).LoopRefs.insert(Head);
    return true;
}

bool Structurizer::constructLoop(int N) {
    auto &Node = G.node(N);
    if (!Node.Succs.empty() || !Node.LoopRefs.count(N))
        return false;
    std::vector<const Stmt *> Exits;
    collectExits(Node.Body, Exits);
    if (Exits.empty())
        return false;
    int After = NoNode;
    for (const Stmt *S : Exits) {
        LoopTag Tag = tagOf(*S);
        if (Tag.Head != N)
            return false;
        if (!S->getIf<BreakStmt>())
            continue;
        if (After != NoNode && After != Tag.Exit)
            return false;
        After = Tag.Exit;
    }

    Node.Body = Block{Stmt::make(LoopStmt{std::move(Node.Body)})};
    Node.LoopRefs.erase(N);
    if (After != NoNode) {
        Node.Succs.push_back({After, nullptr, {}});
        G.node(After).LoopRefs.erase(N);
    }
    return true;
}

bool Structurizer::duplicateNode(int N) {
    auto &Node = G.node(N);
    if (Node.Succs.size() > 1 || Preds[N].size() < 2 ||
        !Node.LoopRefs.empty() || hasSelfLoop(N) || hasPredFrom(N, N))
        return false;

    Block Tail = Node.Body;
    int To = NoNode;
    if (!Node.Succs.empty()) {
        append(Tail, Node.Succs[0].Body);
        To = Node.Succs[0].To;
    }
    for (const PredRef &P : Preds[N]) {
        Edge &In = G.edge(P);
        append(In.Body, Tail);
        In.To = To;
    }
    G.removeNode(N);
    return true;
}

bool Structurizer::duplicateLoop(int N) {
    for (int M : G.liveNodes())
        if (!G.node(M).LoopRefs.empty())
            return false;
    std::optional<std::vector<int>> Nodes = sccNodes(N);
    if (!Nodes)
        return false;
    const int Scc = Sccs.SccOf[N];

    std::vector<int> Entries;
    int Exit = NoNode;
    for (int M : *Nodes) {
        bool FromOutside = false;
        for (const PredRef &P : Preds[M]) {
            if (!inScc(P.From, Scc)) {
                FromOutside = true;
                break;
            }
        }
        if (FromOutside)
            Entries.push_back(M);
        for (const Edge &E : G.node(M).Succs) {
            if (E.To == NoNode || inScc(E.To, Scc))
                continue;
            if (Exit != NoNode && Exit != E.To)
                return false;
            Exit = E.To;
        }
    }
    if (Entries.size() < 2)
        return false;

    // The first entry keeps the original loop; every other one gets a copy.
    for (int EntryNode : llvm::drop_begin(Entries)) {
        const std::string Suffix = "." + G.node(EntryNode).Name;
        std::map<int, int> Copy;
        for (int M : *Nodes) {
            Block Body = G.node(M).Body;
            Copy[M] = G.addNode(G.freshName(G.node(M).Name + Suffix),
                                std::move(Body));
        }
        for (int M : *Nodes) {
            std::vector<Edge> Succs = G.node(M).Succs;
            for (Edge &E : Succs)
                if (Copy.count(E.To))
                    E.To = Copy[E.To];
            G.node(Copy[M]).Succs = std::move(Succs);
        }
        for (const PredRef &P : Preds[EntryNode])
            if (!inScc(P.From, Scc))
                G.edge(P).To = Copy[EntryNode];
    }
    return true;
}

llvm::Expected<Block> Structurizer::run() {
    static const NamedRule Rules[] = {
        {"eliminate-leaf", &Structurizer::eliminateLeaf},
        {"eliminate-bridge", &Structurizer::eliminateBridge},
        {"merge-branches", &Structurizer::mergeBranches},
        {"destruct-loop", &Structurizer::destructLoop},
        {"destruct-nested-loop", &Structurizer::destructNestedLoop},
        {"construct-loop", &Structurizer::constructLoop},
        {"duplicate-node", &Structurizer::duplicateNode},
        {"duplicate-loop", &Structurizer::duplicateLoop},
    };

    while (G.liveNodes().size() != 1 || !G.node(G.getEntry()).Succs.empty()) {
        refresh();
        bool Applied = false;
        for (const NamedRule &R : Rules) {
            for (int N : Sccs.PostOrder) {
                std::string Name = G.node(N).Name;
                if (!(this->*R.Apply)(N))
                    continue;
                if (Options.Trace)
                    *Options.Trace << "  " << R.Name << " " << Name << "\n";
                Applied = true;
                break;
            }
            if (Applied)
                break;
        }
        if (!Applied)
            return llvm::createStringError(
                llvm::inconvertibleErrorCode(),
                "no structurization rule applies; remaining graph:\n" +
                    G.toDot());
        if (G.countStatements() > Options.MaxStatements)
            return llvm::createStringError(
                llvm::inconvertibleErrorCode(),
                "code duplication exceeded the limit of %zu statements",
                Options.MaxStatements);
    }
    return G.node(G.getEntry()).Body;
}

} // namespace

llvm::Expected<Block> structurize(const CfgFunction &F,
                                  const StructurizerOptions &Options) {
    return Structurizer(F, Options).run();
}

} // namespace spolean
