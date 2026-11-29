#include <cstddef>
#include <cstdint>

namespace {
constexpr std::uint64_t low_modulus = 59049;      // 3^10
constexpr std::uint64_t full_modulus = 3486784401; // 3^20
static_assert(full_modulus * full_modulus < UINT64_MAX);
}

extern "C" std::size_t surviving_indices(
    std::uint32_t left, std::uint32_t left_complement,
    const std::uint32_t* right, const std::uint32_t* right_complement,
    const std::uint8_t* digit_ok, std::size_t first, std::size_t last,
    std::uint32_t* output) {
    std::size_t count = 0;
    for (std::size_t i = first; i < last; ++i) {
        const auto d = std::uint64_t(left) * right[i] % full_modulus;
        const auto e = std::uint64_t(left_complement) * right_complement[i] % full_modulus;
        auto difference = (e + full_modulus - d) % full_modulus;
        if (difference % 2) difference += full_modulus;
        const auto x = difference / 2;
        const auto square = x * x % full_modulus;
        if (digit_ok[square % low_modulus] && digit_ok[square / low_modulus]) {
            output[count++] = static_cast<std::uint32_t>(i);
        }
    }
    return count;
}
