#include "frontend/Loader.h"
#include "frontend/Structurizer.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/InitLLVM.h"
#include "llvm/Support/LineIterator.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/ToolOutputFile.h"
#include "llvm/Support/WithColor.h"
#include "llvm/Support/raw_ostream.h"
#include <iostream>
using namespace llvm;

cl::OptionCategory Category("spolean options");
cl::opt<std::string> InputFile(cl::Positional, cl::desc("<input .bc/.ll>"),
                               cl::Required, cl::cat(Category));
cl::opt<std::string> OutputFile("o", cl::desc("Output file (default: stdout)"),
                                cl::value_desc("file"), cl::init("-"),
                                cl::cat(Category));
cl::list<std::string> Primitives(
    "primitive", cl::desc("Treat functions as primitives specified in Lean"),
    cl::value_desc("name,..."), cl::CommaSeparated, cl::cat(Category));

int main(int Argc, char **Argv) {
    InitLLVM X(Argc, Argv);
    cl::HideUnrelatedOptions(Category);
    cl::ParseCommandLineOptions(Argc, Argv,
                                "spolean: LLVM IR to structured Lean code\n");

    LLVMContext Context;
    SMDiagnostic Err;
    std::unique_ptr<llvm::Module> M = parseIRFile(InputFile, Err, Context);
    if (!M) {
        Err.print(Argv[0], errs());
        return 1;
    }
    spolean::LoaderOptions LoaderOpts;
    LoaderOpts.Primitives.insert(Primitives.begin(), Primitives.end());
    for (const std::string &Name : LoaderOpts.Primitives)
        if (!M->getFunction(Name))
            WithColor::warning()
                << "primitive '" << Name << "' is not in this module\n";
    spolean::Module Mod = spolean::loadModule(*M, LoaderOpts);
    for (spolean::Function &F : Mod.Functions) {
        if (!F.Cfg)
            continue;
        Expected<spolean::Block> Body = spolean::structurize(*F.Cfg, {});
        if (!Body) {
            WithColor::warning()
                << F.Name << ": " << toString(Body.takeError()) << "\n";
            continue;
        }
        F.Body = std::move(*Body);
    }
}
