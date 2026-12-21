#include "backend/LeanPrinter.h"
#include "backend/LowSpecPrinter.h"
#include "frontend/Loader.h"
#include "frontend/Structurizer.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/InitLLVM.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/ToolOutputFile.h"
#include "llvm/Support/WithColor.h"
#include "llvm/Support/raw_ostream.h"
using namespace llvm;

cl::OptionCategory Category("spolean options");
cl::opt<std::string> InputFile(cl::Positional, cl::desc("<input .bc/.ll>"),
                               cl::Required, cl::cat(Category));
cl::opt<std::string> OutputFile("o", cl::desc("Output file (default: stdout)"),
                                cl::value_desc("file"), cl::init("-"),
                                cl::cat(Category));
cl::opt<std::string>
    Namespace("namespace",
              cl::desc("Lean namespace of the output, also its module name"),
              cl::init("Generated"), cl::cat(Category));
cl::opt<std::string> LowFile("low-output",
                             cl::desc("Also write the low specs to this file"),
                             cl::value_desc("file"), cl::cat(Category));
cl::opt<std::string> LowNamespace("low-namespace",
                                  cl::desc("Lean namespace of the low specs"),
                                  cl::init("Generated.Low"), cl::cat(Category));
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

    if (Mod.PtrBits != 32) {
        WithColor::error() << "only 32-bit targets are supported, but "
                           << InputFile << " has " << Mod.PtrBits
                           << "-bit pointers\n";
        return 1;
    }
    for (spolean::Function &F : Mod.Functions) {
        if (!F.Cfg)
            continue;
        Expected<spolean::Block> Body = spolean::structurize(*F.Cfg, {});
        if (!Body) {
            F.Error = toString(Body.takeError());
            WithColor::warning() << F.Name << ": " << F.Error << "\n";
            continue;
        }
        F.Body = std::move(*Body);
    }

    std::error_code EC;
    ToolOutputFile Out(OutputFile, EC, sys::fs::OF_Text);
    if (EC) {
        WithColor::error() << "cannot open " << OutputFile << ": "
                           << EC.message() << "\n";
        return 1;
    }
    spolean::printLean(Mod, {Namespace}, Out.os());
    Out.keep();

    if (LowFile.empty())
        return 0;
    ToolOutputFile Low(LowFile, EC, sys::fs::OF_Text);
    if (EC) {
        WithColor::error() << "cannot open " << LowFile << ": " << EC.message()
                           << "\n";
        return 1;
    }
    spolean::printLowSpec(Mod, {LowNamespace, Namespace}, Low.os());
    Low.keep();
}
