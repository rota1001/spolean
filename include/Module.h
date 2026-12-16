#ifndef SPOLEAN_MODULE_H
#define SPOLEAN_MODULE_H

#include <cstdint>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace spolean {

struct StructField {
  std::string Name;
  uint64_t offset = 0;
  uint64_t Size = 0;
};

struct Struct {
  std::string Name;
  uint64_t Size = 0;
  std::vector<StructField> Fields;
};

struct GlobalVar {
  std::string Name;
  uint64_t Size = 0;
  uint64_t Align = 0;
};

struct Param {
  std::string Name;
};

struct Function {
  std::string Name;
  std::vector<Param> Params;
};

struct Module {
  std::string SourceFile;
  std::vector<Struct> Structs;
  std::vector<GlobalVar> Globals;
  std::vector<Function> Functions;
};

} // namespace spolean

#endif // SPOLEAN_MODULE_H
