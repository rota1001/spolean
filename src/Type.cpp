#include "Type.h"

#include <utility>

namespace spolean {

TypeRef Type::getVoid() {
    static const TypeRef Void(new Type(Kind::Void));
    return Void;
}

TypeRef Type::getInt(unsigned Bits) {
    auto *T = new Type(Kind::Int);
    T->Bits = Bits;
    return TypeRef(T);
}

TypeRef Type::getPtr() {
    static const TypeRef Ptr(new Type(Kind::Ptr));
    return Ptr;
}

TypeRef Type::getStruct(std::vector<TypeRef> Fields) {
    auto *T = new Type(Kind::Struct);
    T->Elements = std::move(Fields);
    return TypeRef(T);
}

TypeRef Type::getArray(uint64_t Count, TypeRef Element) {
    auto *T = new Type(Kind::Array);
    T->Count = Count;
    T->Elements.push_back(std::move(Element));
    return TypeRef(T);
}

TypeRef Type::getVector(uint64_t Count, TypeRef Element) {
    auto *T = new Type(Kind::Vector);
    T->Count = Count;
    T->Elements.push_back(std::move(Element));
    return TypeRef(T);
}

TypeRef Type::getUnsupported(std::string Description) {
    auto *T = new Type(Kind::Unsupported);
    T->Description = std::move(Description);
    return TypeRef(T);
}

bool Type::equals(const Type &Other) const {
    if (TheKind != Other.TheKind || Bits != Other.Bits ||
        Count != Other.Count || Description != Other.Description ||
        Elements.size() != Other.Elements.size())
        return false;
    for (size_t I = 0; I < Elements.size(); ++I)
        if (!Elements[I]->equals(*Other.Elements[I]))
            return false;
    return true;
}

} // namespace spolean
