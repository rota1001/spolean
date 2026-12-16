#include "Loader.h"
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

using namespace llvm;

namespace spolean {

class ModuleLoader {
public:
    ModuleLoader(const llvm::Module &M) : M(M), DL(M.getDataLayout()) {}
    Module load();

private:
    void loadStructs();
    void loadGlobals();

    const llvm::Module &M;
    const DataLayout &DL;
    Module Result;
};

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
        // TODO: Deal with initializer
        Result.Globals.push_back(std::move(Var));
    }
}

Module ModuleLoader::load() {
    Result.SourceFile = M.getSourceFileName();
    loadStructs();
    loadGlobals();
    return std::move(Result);
}

Module loadModule(const llvm::Module &M) { return ModuleLoader(M).load(); }

} // namespace spolean
