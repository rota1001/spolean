#include "frontend/FlowGraph.h"
#include "Support.h"

#include "llvm/Support/raw_ostream.h"

#include <cassert>
#include <functional>
#include <queue>

namespace spolean {

namespace {

size_t countStatements(const Block &B) {
    size_t Count = 0;
    for (const StmtRef &S : B) {
        ++Count;
        if (const auto *If = S->getIf<IfStmt>())
            Count += countStatements(If->Then) + countStatements(If->Else);
        else if (const auto *Loop = S->getIf<LoopStmt>())
            Count += countStatements(Loop->Body);
    }
    return Count;
}

} // namespace

FlowGraph::FlowGraph(const CfgFunction &F) {
    for (const CfgBlock &B : F.Blocks) {
        Nodes.push_back({B.Name, B.Body, {}, {}, true});
        Node &N = Nodes.back();
        std::visit(
            Overloaded{
                [](const ExitTerm &) {},
                [&](const BranchTerm &T) {
                    N.Succs.push_back({static_cast<int>(T.Succ), nullptr, {}});
                },
                [&](const CondBranchTerm &T) {
                    N.Succs.push_back(
                        {static_cast<int>(T.TrueSucc), T.Cond, {}});
                    N.Succs.push_back(
                        {static_cast<int>(T.FalseSucc), nullptr, {}});
                },
                [&](const SwitchTerm &T) {
                    for (const auto &[Value, Succ] : T.Cases) {
                        ExprRef Cond = Expr::make(ICmpExpr{
                            Predicate::EQ, Type::getInt(Value.getBitWidth()),
                            T.Cond, Expr::make(IntExpr{Value})});
                        N.Succs.push_back({static_cast<int>(Succ), Cond, {}});
                    }
                    N.Succs.push_back(
                        {static_cast<int>(T.Default), nullptr, {}});
                },
            },
            B.Term);
    }

    // Lower phi nodes: the copies for an edge P -> B run on that edge.
    for (size_t From = 0; From < F.Blocks.size(); From++) {
        for (Edge &E : Nodes[From].Succs) {
            // LLVM guarantees this, and the structurizer relies on it: the
            // function entry is never part of a loop, nor folded into another
            // node.
            assert(E.To != Entry && "function entry has a predecessor");
            std::vector<std::pair<std::string, ExprRef>> Copies;
            for (const Phi &P : F.Blocks[E.To].Phis) {
                for (const auto &[Pre, Value] : P.Incoming) {
                    if (Pre == From) {
                        Copies.emplace_back(P.Dst, Value);
                        break;
                    }
                }
            }
            addPhiCopies(E, Copies);
        }
    }

    cutUnreachable();
}

void FlowGraph::addPhiCopies(
    Edge &E, const std::vector<std::pair<std::string, ExprRef>> &Copies) {
    if (Copies.empty())
        return;
    std::vector<std::string> Temps;
    for (const auto &[Dst, Value] : Copies) {
        Temps.push_back("__spl.phi." + std::to_string(PhiCnt++));
        E.Body.push_back(Stmt::make(AssignStmt{Temps.back(), Value}));
    }
    for (size_t I = 0; I < Copies.size(); ++I)
        E.Body.push_back(Stmt::make(
            AssignStmt{Copies[I].first, Expr::make(VarExpr{Temps[I]})}));
}

void FlowGraph::cutUnreachable() {
    if (Nodes.empty())
        return;
    std::vector<bool> Vis(Nodes.size(), false);
    std::queue<int> Q;
    Q.push(Entry);
    Vis[Entry] = true;
    while (!Q.empty()) {
        int Now = Q.front();
        Q.pop();
        for (const Edge &E : Nodes[Now].Succs) {
            if (E.To == NoNode || Vis[E.To])
                continue;
            Vis[E.To] = true;
            Q.push(E.To);
        }
    }
    for (size_t I = 0; I < Nodes.size(); I++) {
        if (!Vis[I])
            Nodes[I].Alive = false;
    }
}

int FlowGraph::addNode(std::string Name, Block Body) {
    Node N;
    N.Name = std::move(Name);
    N.Body = std::move(Body);
    Nodes.push_back(std::move(N));
    return static_cast<int>(Nodes.size() - 1);
}

std::vector<int> FlowGraph::liveNodes() const {
    std::vector<int> Live;
    for (size_t I = 0; I < Nodes.size(); I++)
        if (Nodes[I].Alive)
            Live.push_back(static_cast<int>(I));
    return Live;
}

std::vector<std::vector<FlowGraph::PredRef>>
FlowGraph::computePredecessors() const {
    std::vector<std::vector<PredRef>> Preds(Nodes.size());
    for (size_t From = 0; From < Nodes.size(); From++) {
        if (!Nodes[From].Alive)
            continue;
        const std::vector<Edge> &Succs = Nodes[From].Succs;
        for (size_t I = 0; I < Succs.size(); I++)
            if (Succs[I].To != NoNode)
                Preds[Succs[I].To].push_back({static_cast<int>(From), I});
    }
    return Preds;
}

FlowGraph::SccInfo FlowGraph::computeSccs() const {
    SccInfo Info;
    Info.SccOf.assign(Nodes.size(), -1);
    std::vector<bool> Visited(Nodes.size(), false);

    std::function<void(int)> Forward = [&](int N) {
        Visited[N] = true;
        for (const Edge &E : Nodes[N].Succs)
            if (E.To != NoNode && !Visited[E.To])
                Forward(E.To);
        Info.PostOrder.push_back(N);
    };
    if (Nodes[Entry].Alive)
        Forward(Entry);
    for (int N : liveNodes())
        if (!Visited[N])
            Forward(N);

    std::vector<std::vector<PredRef>> Preds = computePredecessors();
    int NextScc = 0;
    std::function<void(int)> Backward = [&](int N) {
        Info.SccOf[N] = NextScc;
        for (const PredRef &P : Preds[N])
            if (Info.SccOf[P.From] == -1)
                Backward(P.From);
    };
    for (auto It = Info.PostOrder.rbegin(); It != Info.PostOrder.rend(); ++It)
        if (Info.SccOf[*It] == -1) {
            Backward(*It);
            NextScc++;
        }
    return Info;
}

std::string FlowGraph::freshName(const std::string &Base) const {
    auto Taken = [&](const std::string &Name) {
        for (const Node &N : Nodes)
            if (N.Name == Name)
                return true;
        return false;
    };
    if (!Taken(Base))
        return Base;
    for (unsigned I = 1;; I++) {
        std::string Name = Base + "." + std::to_string(I);
        if (!Taken(Name))
            return Name;
    }
}

size_t FlowGraph::countStatements() const {
    size_t Count = 0;
    for (const Node &N : Nodes) {
        if (!N.Alive)
            continue;
        Count += spolean::countStatements(N.Body);
        for (const Edge &E : N.Succs)
            Count += spolean::countStatements(E.Body);
    }
    return Count;
}

std::string FlowGraph::toDot() const {
    std::string S;
    llvm::raw_string_ostream OS(S);
    OS << "digraph flow {\n";
    for (int N : liveNodes()) {
        OS << "  n" << N << " [label=\"" << Nodes[N].Name << " ("
           << spolean::countStatements(Nodes[N].Body) << ")";
        if (N == Entry)
            OS << " entry";
        OS << "\"];\n";
        for (const Edge &E : Nodes[N].Succs) {
            if (E.To == NoNode)
                continue;
            OS << "  n" << N << " -> n" << E.To;
            if (E.Cond)
                OS << " [label=\"cond\"]";
            OS << ";\n";
        }
    }
    OS << "}\n";
    return S;
}

} // namespace spolean
