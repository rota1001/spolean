#include "frontend/Loader.h"
#include "Module.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/BinaryFormat/Dwarf.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DebugInfo.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/Support/raw_ostream.h"
#include <map>

using namespace llvm;

namespace spolean {

class ModuleLoader;

class FunctionLoader {
public:
    FunctionLoader(ModuleLoader &Parent, const llvm::Function *F)
        : Parent(Parent), F(F) {}

    CfgFunction load();
    std::vector<Param> params();

    ExprRef operand(const Value &V);

private:
    std::string nameOf(const Value &V);
    ExprRef pureOperator(const User &U, unsigned Opcode);
    ExprRef gep(const GEPOperator &G);
    ExprRef constant(const Constant &C);
    void convertInstruction(const Instruction &I, Block &Out);
    void convertCall(const CallInst &CI, Block &Out);
    Terminator convertTerminator(const Instruction &I, Block &Out);

    ModuleLoader &Parent;
    const llvm::Function *F;
    DenseMap<const Value *, std::string> Names;
    DenseMap<const BasicBlock *, unsigned> BlockIndex;
    unsigned NextSlot = 0;
};

class ModuleLoader {
public:
    ModuleLoader(const llvm::Module &M, const LoaderOptions &Options)
        : M(M), DL(M.getDataLayout()), Options(Options) {}
    Module load();
    const DataLayout &dataLayout() const { return DL; }

private:
    void loadStructs();
    void loadGlobals();

    const llvm::Module &M;
    const DataLayout &DL;
    const LoaderOptions &Options;
    Module Result;
};

std::string describe(const Value &V) {
    std::string S;
    raw_string_ostream OS(S);
    V.print(OS);
    return StringRef(S).trim().str();
}

std::string describe(const llvm::Type &T) {
    std::string S;
    raw_string_ostream OS(S);
    T.print(OS);
    return S;
}

TypeRef convertType(const llvm::Type &T) {
    if (T.isVoidTy())
        return Type::getVoid();
    if (const auto *IT = dyn_cast<IntegerType>(&T))
        return Type::getInt(IT->getBitWidth());
    if (T.isPointerTy())
        return Type::getPtr();
    if (const auto *ST = dyn_cast<StructType>(&T)) {
        std::vector<TypeRef> Fields;
        for (llvm::Type *E : ST->elements())
            Fields.push_back(convertType(*E));
        return Type::getStruct(std::move(Fields));
    }
    if (const auto *AT = dyn_cast<ArrayType>(&T))
        return Type::getArray(AT->getNumElements(),
                              convertType(*AT->getElementType()));
    if (const auto *VT = dyn_cast<FixedVectorType>(&T))
        return Type::getVector(VT->getNumElements(),
                               convertType(*VT->getElementType()));
    return Type::getUnsupported(describe(T));
}

std::optional<BinaryOp> convertBinaryOp(unsigned Opcode) {
    switch (Opcode) {
    case Instruction::Add:
        return BinaryOp::Add;
    case Instruction::Sub:
        return BinaryOp::Sub;
    case Instruction::Mul:
        return BinaryOp::Mul;
    case Instruction::UDiv:
        return BinaryOp::UDiv;
    case Instruction::SDiv:
        return BinaryOp::SDiv;
    case Instruction::URem:
        return BinaryOp::URem;
    case Instruction::SRem:
        return BinaryOp::SRem;
    case Instruction::Shl:
        return BinaryOp::Shl;
    case Instruction::LShr:
        return BinaryOp::LShr;
    case Instruction::AShr:
        return BinaryOp::AShr;
    case Instruction::And:
        return BinaryOp::And;
    case Instruction::Or:
        return BinaryOp::Or;
    case Instruction::Xor:
        return BinaryOp::Xor;
    default:
        return std::nullopt;
    }
}

std::optional<CastOp> convertCastOp(unsigned Opcode) {
    switch (Opcode) {
    case Instruction::Trunc:
        return CastOp::Trunc;
    case Instruction::ZExt:
        return CastOp::ZExt;
    case Instruction::SExt:
        return CastOp::SExt;
    case Instruction::PtrToInt:
        return CastOp::PtrToInt;
    case Instruction::IntToPtr:
        return CastOp::IntToPtr;
    case Instruction::BitCast:
    case Instruction::AddrSpaceCast:
        return CastOp::BitCast;
    default:
        return std::nullopt;
    }
}

std::optional<Predicate> convertPredicate(CmpInst::Predicate P) {
    switch (P) {
    case CmpInst::ICMP_EQ:
        return Predicate::EQ;
    case CmpInst::ICMP_NE:
        return Predicate::NE;
    case CmpInst::ICMP_UGT:
        return Predicate::UGT;
    case CmpInst::ICMP_UGE:
        return Predicate::UGE;
    case CmpInst::ICMP_ULT:
        return Predicate::ULT;
    case CmpInst::ICMP_ULE:
        return Predicate::ULE;
    case CmpInst::ICMP_SGT:
        return Predicate::SGT;
    case CmpInst::ICMP_SGE:
        return Predicate::SGE;
    case CmpInst::ICMP_SLT:
        return Predicate::SLT;
    case CmpInst::ICMP_SLE:
        return Predicate::SLE;
    default:
        return std::nullopt;
    }
}

std::optional<RmwOp> convertRmwOp(AtomicRMWInst::BinOp Op) {
    switch (Op) {
    case AtomicRMWInst::Xchg:
        return RmwOp::Xchg;
    case AtomicRMWInst::Add:
        return RmwOp::Add;
    case AtomicRMWInst::Sub:
        return RmwOp::Sub;
    case AtomicRMWInst::And:
        return RmwOp::And;
    case AtomicRMWInst::Nand:
        return RmwOp::Nand;
    case AtomicRMWInst::Or:
        return RmwOp::Or;
    case AtomicRMWInst::Xor:
        return RmwOp::Xor;
    case AtomicRMWInst::Max:
        return RmwOp::Max;
    case AtomicRMWInst::Min:
        return RmwOp::Min;
    case AtomicRMWInst::UMax:
        return RmwOp::UMax;
    case AtomicRMWInst::UMin:
        return RmwOp::UMin;
    default:
        return std::nullopt;
    }
}

/// Intrinsics that carry no semantics for the verified program.
bool isIgnoredIntrinsic(Intrinsic::ID ID) {
    switch (ID) {
    case Intrinsic::dbg_declare:
    case Intrinsic::dbg_value:
    case Intrinsic::dbg_assign:
    case Intrinsic::dbg_label:
    case Intrinsic::lifetime_start:
    case Intrinsic::lifetime_end:
    case Intrinsic::experimental_noalias_scope_decl:
    case Intrinsic::donothing:
    case Intrinsic::sideeffect:
    case Intrinsic::var_annotation:
    case Intrinsic::invariant_start:
    case Intrinsic::invariant_end:
        return true;
    default:
        return false;
    }
}

/// Side-effect free integer intrinsics with a Lean semantics.
bool isPureIntrinsic(Intrinsic::ID ID) {
    switch (ID) {
    case Intrinsic::umin:
    case Intrinsic::umax:
    case Intrinsic::smin:
    case Intrinsic::smax:
    case Intrinsic::abs:
    case Intrinsic::ctpop:
    case Intrinsic::ctlz:
    case Intrinsic::cttz:
    case Intrinsic::bswap:
    case Intrinsic::bitreverse:
    case Intrinsic::fshl:
    case Intrinsic::fshr:
    case Intrinsic::uadd_sat:
    case Intrinsic::usub_sat:
    case Intrinsic::sadd_sat:
    case Intrinsic::ssub_sat:
    case Intrinsic::uadd_with_overflow:
    case Intrinsic::usub_with_overflow:
    case Intrinsic::umul_with_overflow:
    case Intrinsic::sadd_with_overflow:
    case Intrinsic::ssub_with_overflow:
    case Intrinsic::smul_with_overflow:
    case Intrinsic::expect:
        return true;
    default:
        return false;
    }
}

/// Turns `llvm.umul.with.overflow` into `umul.with.overflow`.
std::string intrinsicBaseName(Intrinsic::ID ID) {
    StringRef Name = Intrinsic::getBaseName(ID);
    Name.consume_front("llvm.");
    return Name.str();
}

std::string FunctionLoader::nameOf(const Value &V) {
    auto It = Names.find(&V);
    if (It != Names.end())
        return It->second;
    std::string Name =
        V.hasName() ? V.getName().str() : "%" + std::to_string(NextSlot++);
    Names[&V] = Name;
    return Name;
}

std::vector<Param> FunctionLoader::params() {
    std::vector<Param> Params;
    for (const Argument &A : F->args())
        Params.push_back({nameOf(A), convertType(*A.getType())});
    return Params;
}

ExprRef FunctionLoader::operand(const Value &V) {
    if (isa<Argument>(V) || isa<Instruction>(V))
        return Expr::make(VarExpr{nameOf(V)});
    if (const auto *C = dyn_cast<Constant>(&V))
        return constant(*C);
    return Expr::make(UnsupportedExpr{describe(V)});
}

ExprRef FunctionLoader::constant(const Constant &C) {
    if (const auto *CI = dyn_cast<ConstantInt>(&C))
        return Expr::make(IntExpr{CI->getValue()});
    if (isa<ConstantPointerNull>(C))
        return Expr::make(NullExpr{});
    if (isa<UndefValue>(C))
        return Expr::make(UndefExpr{convertType(*C.getType())});
    if (isa<ConstantAggregateZero>(C))
        return Expr::make(ZeroExpr{convertType(*C.getType())});
    if (const auto *GV = dyn_cast<GlobalValue>(&C))
        return Expr::make(GlobalExpr{GV->getName().str()});
    if (isa<ConstantAggregate>(C) || isa<ConstantDataSequential>(C)) {
        AggregateExpr Agg{convertType(*C.getType()), {}};
        for (unsigned I = 0;; ++I) {
            const Constant *E = C.getAggregateElement(I);
            if (!E)
                break;
            Agg.Elements.push_back(constant(*E));
        }
        return Expr::make(std::move(Agg));
    }
    if (const auto *CE = dyn_cast<ConstantExpr>(&C))
        if (ExprRef E = pureOperator(*CE, CE->getOpcode()))
            return E;
    return Expr::make(UnsupportedExpr{describe(C)});
}

ExprRef FunctionLoader::gep(const GEPOperator &G) {
    const DataLayout &DL = Parent.dataLayout();
    GepExpr Result{operand(*G.getPointerOperand()), 0, {}};
    for (auto It = gep_type_begin(G), End = gep_type_end(G); It != End; ++It) {
        const Value *Index = It.getOperand();
        if (StructType *ST = It.getStructTypeOrNull()) {
            unsigned Field = cast<ConstantInt>(Index)->getZExtValue();
            Result.Offset += DL.getStructLayout(ST)->getElementOffset(Field);
            continue;
        }
        int64_t Scale = It.getSequentialElementStride(DL);
        if (const auto *CI = dyn_cast<ConstantInt>(Index)) {
            Result.Offset += CI->getSExtValue() * Scale;
            continue;
        }
        Result.Indices.emplace_back(operand(*Index), Scale);
    }
    return Expr::make(std::move(Result));
}

ExprRef FunctionLoader::pureOperator(const User &U, unsigned Opcode) {
    if (std::optional<BinaryOp> Op = convertBinaryOp(Opcode)) {
        if (!U.getType()->isIntegerTy())
            return nullptr;
        ArithFlags Flags;
        if (const auto *OBO = dyn_cast<OverflowingBinaryOperator>(&U)) {
            Flags.NUW = OBO->hasNoUnsignedWrap();
            Flags.NSW = OBO->hasNoSignedWrap();
        }
        if (const auto *PEO = dyn_cast<PossiblyExactOperator>(&U))
            Flags.Exact = PEO->isExact();
        return Expr::make(
            BinaryExpr{*Op, Flags, U.getType()->getIntegerBitWidth(),
                       operand(*U.getOperand(0)), operand(*U.getOperand(1))});
    }
    if (Opcode == Instruction::ICmp) {
        auto P = isa<CmpInst>(U) ? cast<CmpInst>(U).getPredicate()
                                 : static_cast<CmpInst::Predicate>(
                                       cast<ConstantExpr>(U).getPredicate());
        std::optional<Predicate> Pred = convertPredicate(P);
        if (!Pred || U.getOperand(0)->getType()->isVectorTy())
            return nullptr;
        return Expr::make(
            ICmpExpr{*Pred, convertType(*U.getOperand(0)->getType()),
                     operand(*U.getOperand(0)), operand(*U.getOperand(1))});
    }
    if (std::optional<CastOp> Op = convertCastOp(Opcode))
        return Expr::make(
            CastExpr{*Op, convertType(*U.getOperand(0)->getType()),
                     convertType(*U.getType()), operand(*U.getOperand(0))});
    if (Opcode == Instruction::Select)
        return Expr::make(SelectExpr{operand(*U.getOperand(0)),
                                     operand(*U.getOperand(1)),
                                     operand(*U.getOperand(2))});
    if (Opcode == Instruction::GetElementPtr)
        return gep(cast<GEPOperator>(U));
    if (const auto *EV = dyn_cast<ExtractValueInst>(&U))
        return Expr::make(ExtractValueExpr{
            operand(*EV->getAggregateOperand()),
            std::vector<unsigned>(EV->idx_begin(), EV->idx_end())});
    if (const auto *IV = dyn_cast<InsertValueInst>(&U))
        return Expr::make(InsertValueExpr{
            operand(*IV->getAggregateOperand()),
            operand(*IV->getInsertedValueOperand()),
            std::vector<unsigned>(IV->idx_begin(), IV->idx_end())});
    if (Opcode == Instruction::Freeze)
        // A frozen undef is not modelled; the operand stays opaque, which only
        // makes the semantics more conservative.
        return operand(*U.getOperand(0));
    return nullptr;
}

Terminator FunctionLoader::convertTerminator(const Instruction &I, Block &Out) {
    if (const auto *BI = dyn_cast<BranchInst>(&I)) {
        if (BI->isUnconditional())
            return BranchTerm{BlockIndex.lookup(BI->getSuccessor(0))};
        return CondBranchTerm{operand(*BI->getCondition()),
                              BlockIndex.lookup(BI->getSuccessor(0)),
                              BlockIndex.lookup(BI->getSuccessor(1))};
    }
    if (const auto *SI = dyn_cast<SwitchInst>(&I)) {
        SwitchTerm Term{operand(*SI->getCondition()),
                        BlockIndex.lookup(SI->getDefaultDest()),
                        {}};
        for (const auto &Case : SI->cases())
            Term.Cases.emplace_back(Case.getCaseValue()->getValue(),
                                    BlockIndex.lookup(Case.getCaseSuccessor()));
        return Term;
    }
    if (const auto *RI = dyn_cast<ReturnInst>(&I)) {
        const Value *RV = RI->getReturnValue();
        Out.push_back(Stmt::make(ReturnStmt{RV ? operand(*RV) : nullptr}));
        return ExitTerm{};
    }
    if (isa<UnreachableInst>(I)) {
        Out.push_back(Stmt::make(UnreachableStmt{}));
        return ExitTerm{};
    }
    Out.push_back(Stmt::make(UnsupportedStmt{describe(I)}));
    return ExitTerm{};
}

void FunctionLoader::convertCall(const CallInst &CI, Block &Out) {
    std::optional<std::string> Dst;
    if (!CI.getType()->isVoidTy())
        Dst = nameOf(CI);

    if (const auto *IA = dyn_cast<InlineAsm>(CI.getCalledOperand())) {
        // TODO: Support inline assembly
        Out.push_back(Stmt::make(UnsupportedStmt{describe(CI)}));
        return;
    }

    if (const llvm::Function *Callee = CI.getCalledFunction()) {
        Intrinsic::ID ID = Callee->getIntrinsicID();
        if (isIgnoredIntrinsic(ID))
            return;
        if (ID == Intrinsic::assume) {
            Out.push_back(
                Stmt::make(AssumeStmt{operand(*CI.getArgOperand(0))}));
            return;
        }
        if (isPureIntrinsic(ID)) {
            if (ID == Intrinsic::expect) {
                Out.push_back(Stmt::make(
                    AssignStmt{*Dst, operand(*CI.getArgOperand(0))}));
                return;
            }
            IntrinsicExpr Intr{
                intrinsicBaseName(ID), convertType(*CI.getType()), {}};
            for (const Use &A : CI.args())
                Intr.Args.push_back(operand(*A));
            Out.push_back(
                Stmt::make(AssignStmt{*Dst, Expr::make(std::move(Intr))}));
            return;
        }
    }

    CallStmt Call{Dst, operand(*CI.getCalledOperand()), {}};
    for (const Use &A : CI.args())
        Call.Args.push_back(operand(*A));
    Out.push_back(Stmt::make(std::move(Call)));
}

void FunctionLoader::convertInstruction(const Instruction &I, Block &Out) {
    if (ExprRef E = pureOperator(I, I.getOpcode())) {
        Out.push_back(Stmt::make(AssignStmt{nameOf(I), E}));
        return;
    }
    if (const auto *LI = dyn_cast<LoadInst>(&I)) {
        Out.push_back(Stmt::make(
            LoadStmt{nameOf(I), convertType(*LI->getType()),
                     operand(*LI->getPointerOperand()), LI->isVolatile()}));
        return;
    }
    if (const auto *SI = dyn_cast<StoreInst>(&I)) {
        Out.push_back(Stmt::make(
            StoreStmt{convertType(*SI->getValueOperand()->getType()),
                      operand(*SI->getPointerOperand()),
                      operand(*SI->getValueOperand()), SI->isVolatile()}));
        return;
    }
    if (const auto *AI = dyn_cast<AllocaInst>(&I)) {
        std::optional<TypeSize> Size =
            AI->getAllocationSize(Parent.dataLayout());
        if (!Size || Size->isScalable()) {
            Out.push_back(Stmt::make(UnsupportedStmt{describe(I)}));
            return;
        }
        Out.push_back(Stmt::make(
            AllocaStmt{nameOf(I), convertType(*AI->getAllocatedType()),
                       Size->getFixedValue()}));
        return;
    }
    if (const auto *CI = dyn_cast<CallInst>(&I)) {
        convertCall(*CI, Out);
        return;
    }
    if (const auto *RMW = dyn_cast<AtomicRMWInst>(&I)) {
        if (std::optional<RmwOp> Op = convertRmwOp(RMW->getOperation())) {
            Out.push_back(Stmt::make(
                AtomicRmwStmt{nameOf(I), *Op, convertType(*RMW->getType()),
                              operand(*RMW->getPointerOperand()),
                              operand(*RMW->getValOperand())}));
            return;
        }
    }
    if (const auto *CX = dyn_cast<AtomicCmpXchgInst>(&I)) {
        Out.push_back(Stmt::make(CmpXchgStmt{
            nameOf(I), convertType(*CX->getCompareOperand()->getType()),
            operand(*CX->getPointerOperand()),
            operand(*CX->getCompareOperand()),
            operand(*CX->getNewValOperand())}));
        return;
    }
    if (isa<FenceInst>(I)) {
        Out.push_back(Stmt::make(FenceStmt{}));
        return;
    }
    Out.push_back(Stmt::make(UnsupportedStmt{describe(I)}));
}

CfgFunction FunctionLoader::load() {
    CfgFunction Cfg;
    for (const BasicBlock &BB : *F) {
        BlockIndex[&BB] = Cfg.Blocks.size();
        CfgBlock Block;
        Block.Name = BB.hasName() ? BB.getName().str()
                                  : "bb" + std::to_string(Cfg.Blocks.size());
        Cfg.Blocks.push_back(std::move(Block));
    }
    for (const BasicBlock &BB : *F) {
        CfgBlock &Block = Cfg.Blocks[BlockIndex.lookup(&BB)];
        for (const Instruction &I : BB) {
            if (const auto *PN = dyn_cast<PHINode>(&I)) {
                Phi P{nameOf(*PN), {}};
                for (unsigned K = 0; K < PN->getNumIncomingValues(); ++K)
                    P.Incoming.emplace_back(
                        BlockIndex.lookup(PN->getIncomingBlock(K)),
                        operand(*PN->getIncomingValue(K)));
                Block.Phis.push_back(std::move(P));
            } else if (I.isTerminator()) {
                Block.Term = convertTerminator(I, Block.Body);
            } else {
                convertInstruction(I, Block.Body);
            }
        }
    }
    return Cfg;
}

void ModuleLoader::loadStructs() {
    DebugInfoFinder Finder;
    Finder.processModule(M);

    DenseMap<const DIType *, StringRef> TypedefNames;
    for (const DIType *T : Finder.types())
        if (const auto *DT = dyn_cast<DIDerivedType>(T))
            if (DT->getTag() == dwarf::DW_TAG_typedef && DT->getBaseType())
                TypedefNames.try_emplace(DT->getBaseType(), DT->getName());

    std::set<std::string> Seen;
    for (const DIType *T : Finder.types()) {
        const auto *CT = dyn_cast<DICompositeType>(T);
        if (!CT || CT->isForwardDecl())
            continue;
        if (CT->getTag() != dwarf::DW_TAG_structure_type &&
            CT->getTag() != dwarf::DW_TAG_union_type)
            continue;
        std::string Name = CT->getName().str();
        if (Name.empty())
            Name = TypedefNames.lookup(CT).str();
        if (Name.empty() || !Seen.insert(Name).second)
            continue;

        Struct NewStruct{Name, CT->getSizeInBits() / 8, {}};
        for (const DINode *E : CT->getElements()) {
            const auto *Member = dyn_cast<DIDerivedType>(E);
            if (!Member || Member->getTag() != dwarf::DW_TAG_member ||
                Member->getName().empty())
                continue;
            NewStruct.Fields.push_back({Member->getName().str(),
                                        Member->getOffsetInBits() / 8,
                                        Member->getSizeInBits() / 8});
        }
        Result.Structs.push_back(std::move(NewStruct));
    }
}

void ModuleLoader::loadGlobals() {
    for (const GlobalVariable &GV : M.globals()) {
        if (GV.getName().starts_with("llvm."))
            continue;
        GlobalVar Var;
        Var.Name = GV.getName().str();
        Var.Ty = convertType(*GV.getValueType());
        Var.IsConstant = GV.isConstant();
        Var.Size = DL.getTypeAllocSize(GV.getValueType());
        Var.Align = GV.getAlign() ? GV.getAlign()->value() : 0;
        if (GV.hasInitializer()) {
            FunctionLoader Loader(*this, nullptr);
            Var.Init = Loader.operand(*GV.getInitializer());
        }
        Result.Globals.push_back(std::move(Var));
    }
}

Module ModuleLoader::load() {
    Result.SourceFile = M.getSourceFileName();
    Result.PtrBits = DL.getPointerSizeInBits();
    loadStructs();
    loadGlobals();

    for (const llvm::Function &F : M) {
        if (F.isIntrinsic())
            continue;
        FunctionLoader Loader(*this, &F);
        Function Fn;
        Fn.Name = F.getName().str();
        Fn.ReturnTy = convertType(*F.getReturnType());
        Fn.Params = Loader.params();
        Fn.IsDeclaration = F.isDeclaration();
        Fn.IsPrimitive = Options.Primitives.count(Fn.Name);
        if (!Fn.IsDeclaration && !Fn.IsPrimitive)
            Fn.Cfg = Loader.load();
        Result.Functions.push_back(std::move(Fn));
    }

    return std::move(Result);
}

Module loadModule(const llvm::Module &M, const LoaderOptions &Options) {
    return ModuleLoader(M, Options).load();
}

} // namespace spolean
