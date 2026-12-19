#ifndef SPOLEAN_SUPPORT_H
#define SPOLEAN_SUPPORT_H

namespace spolean {

template <class... Fs> struct Overloaded : Fs... {
    using Fs::operator()...;
};
template <class... Fs> Overloaded(Fs...) -> Overloaded<Fs...>;

} // namespace spolean

#endif // SPOLEAN_SUPPORT_H
