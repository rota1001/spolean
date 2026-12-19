#ifndef SPOLEAN_TYPE_H
#define SPOLEAN_TYPE_H

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace spolean {

class Type;
using TypeRef = std::shared_ptr<const Type>;

class Type {
public:
    enum class Kind { Void, Int, Ptr, Struct, Array, Vector, Unsupported };

    static TypeRef getVoid();
    static TypeRef getInt(unsigned Bits);
    static TypeRef getPtr();
    static TypeRef getStruct(std::vector<TypeRef> Fields);
    static TypeRef getArray(uint64_t Count, TypeRef Element);
    static TypeRef getVector(uint64_t Count, TypeRef Element);
    static TypeRef getUnsupported(std::string Description);

    Kind getKind() const { return TheKind; }

    /// Bit width of an integer type.
    unsigned getBits() const { return Bits; }
    /// Element count of an array or vector type.
    uint64_t getCount() const { return Count; }
    /// Fields of a struct, or the single element type of an array or vector.
    const std::vector<TypeRef> &getElements() const { return Elements; }
    const std::string &getDescription() const { return Description; }

private:
    explicit Type(Kind K) : TheKind(K) {}

    Kind TheKind;
    unsigned Bits = 0;
    uint64_t Count = 0;
    std::vector<TypeRef> Elements;
    std::string Description;
};

} // namespace spolean

#endif // SPOLEAN_TYPE_H
