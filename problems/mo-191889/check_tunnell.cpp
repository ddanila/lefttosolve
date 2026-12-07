#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using Word = std::uint32_t;
using Wide = std::uint64_t;
constexpr Word modulus = 469'762'049;  // 7 * 2^26 + 1
constexpr Word generator = 3;
constexpr Word supported_upper = 178'956'969;  // 3*((upper-1)/8+1)-2 fits in 2^26.
static_assert(2 * (2 * 3345 + 1) * (2 * 4730 + 1) < modulus);

constexpr Word multiply(Word a, Word b) {
    return Wide(a) * b % modulus;
}

constexpr Word power(Word base, Word exponent) {
    Word result = 1;
    while (exponent != 0) {
        if (exponent & 1) result = multiply(result, base);
        base = multiply(base, base);
        exponent >>= 1;
    }
    return result;
}

static_assert(power(generator, (modulus - 1) / 2) == modulus - 1);

void transform(std::vector<Word>& a, bool inverse) {
    const std::size_t n = a.size();
    for (std::size_t i = 1, j = 0; i < n; ++i) {
        std::size_t bit = n >> 1;
        while (j & bit) {
            j ^= bit;
            bit >>= 1;
        }
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (std::size_t length = 2; length <= n; length *= 2) {
        Word step = power(generator, (modulus - 1) / length);
        if (inverse) step = power(step, modulus - 2);
        for (std::size_t i = 0; i < n; i += length) {
            Word w = 1;
            for (std::size_t j = 0; j < length / 2; ++j) {
                Word x = a[i+j], y = multiply(a[i+j+length/2], w);
                Word sum = x + y;
                a[i+j] = sum >= modulus ? sum - modulus : sum;
                a[i+j+length/2] = x >= y ? x - y : x + modulus - y;
                w = multiply(w, step);
            }
        }
    }
    if (inverse) {
        const Word scale = power(n, modulus - 2);
        for (auto& x : a) x = multiply(x, scale);
    }
}

std::vector<bool> admissible(Word upper) {
    std::vector<bool> prime(upper + 1, true), allowed(upper + 1, true);
    for (Wide p = 2; p <= upper; ++p) {
        if (!prime[p]) continue;
        for (Wide n = p*p; n <= upper; n += p) prime[n] = false;
        const Wide step = p % 8 == 1 ? p*p : p;
        for (Wide n = step; n <= upper; n += step) allowed[n] = false;
    }
    return allowed;
}

int direct_difference(int b) {
    int result = 0;
    for (int z = 0; 8*z*z <= b; ++z)
        for (int v = 0; 16*v*v + 8*z*z < b; ++v) {
            const int yy = b - 16*v*v - 8*z*z;
            const int y = std::sqrt(yy);
            if (y*y == yy)
                result += (v == 0 ? 1 : 2) * (z == 0 ? 1 : 2) * (z % 2 == 0 ? 2 : -2);
        }
    return result;
}

int main(int argc, char** argv) {
    Word upper = 10'000'000;
    if (argc == 2) {
        const std::string_view input(argv[1]);
        const auto result = std::from_chars(input.begin(), input.end(), upper);
        if (result.ec != std::errc{} || result.ptr != input.end()) return 2;
    } else if (argc != 1) {
        std::cerr << "usage: check_tunnell [upper-b]\n";
        return 2;
    }
    if (upper <= 10'000 || upper > supported_upper) {
        std::cerr << "upper-b must be between 10001 and 178956969\n";
        return 2;
    }
    const std::size_t count = (upper - 1) / 8 + 1;
    std::size_t length = 1;
    while (length < 3*count-2) length *= 2;
    // The full product fits in the transform, so high degrees cannot wrap.
    std::vector<Word> first(length), next(length);
    first[0] = 1;
    for (Wide v = 1; 2*v*v < count; ++v) first[2*v*v] = 2;
    for (Wide j = 0; j*(j+1)/2 < count; ++j) next[j*(j+1)/2] = 2;
    transform(first, false);
    transform(next, false);
    for (std::size_t i = 0; i < length; ++i) first[i] = multiply(first[i], next[i]);

    std::fill(next.begin(), next.end(), 0);
    next[0] = 1;
    for (Wide z = 1; z*z < count; ++z) next[z*z] = z % 2 == 0 ? 2 : modulus-2;
    transform(next, false);
    for (std::size_t i = 0; i < length; ++i) first[i] = multiply(first[i], next[i]);
    transform(first, true);

    for (Word b = 1; b <= 10'000; b += 8) {
        int direct = direct_difference(b);
        Word expected = direct >= 0 ? direct : modulus + direct;
        if (first[(b-1)/8] != expected) {
            std::cerr << "coefficient check failed at b = " << b << '\n';
            return 1;
        }
    }

    const auto allowed = admissible(upper);
    Word tested = 0, survived = 0;
    for (Word b = 10'001; b <= upper; b += 16) {
        if (!allowed[b]) continue;
        ++tested;
        if (first[(b-1)/8] == 0) {
            ++survived;
            std::cout << b << '\n';
        }
    }
    std::cerr << "tested " << tested << ", survived " << survived << '\n';
}
