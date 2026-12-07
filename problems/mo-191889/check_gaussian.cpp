#include <algorithm>
#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string_view>
#include <utility>
#include <vector>

using I64 = int64_t;
using Wide = unsigned __int128;

constexpr I64 upper = 30'071'232'849LL;
constexpr int wheel = 64 * 3 * 5 * 7;
constexpr std::array moduli{11, 13, 17, 19, 23, 29, 31};
static_assert(I64(63) * wheel * (I64(63) * wheel) > upper);

Wide cutoff() {
    Wide value = 0;
    for (char digit : std::string_view("3088257489493360278725196965477359217"))
        value = 10 * value + (digit - '0');
    return value;
}

I64 root(I64 n) {
    I64 r = std::sqrt(static_cast<long double>(n));
    while (Wide(r + 1) * (r + 1) <= Wide(n)) ++r;
    while (Wide(r) * r > Wide(n)) --r;
    return r;
}

bool factors_are_one_mod_eight(I64 n) {
    for (I64 p = 2; p * p <= n; ++p) {
        if (n % p != 0) continue;
        if (p % 8 != 1) return false;
        while (n % p == 0) n /= p;
    }
    return n == 1 || n % 8 == 1;
}

I64 largest_cofactor(I64 lower) {
    const Wide bound = (cutoff() - 1) / (Wide(lower) * lower * lower);
    I64 lo = 0, hi = I64(1) << 61;
    while (hi - lo > 1) {
        const I64 mid = lo + (hi - lo) / 2;
        if (Wide(mid) * mid <= bound) lo = mid;
        else hi = mid;
    }
    return lo;
}

I64 largest_norm(I64 lower, I64 k) {
    I64 lo = lower - 1, hi = upper + 1;
    const Wide bound = (cutoff() - 1) / (Wide(k) * k);
    while (hi - lo > 1) {
        const I64 mid = lo + (hi - lo) / 2;
        if (Wide(mid) * mid * mid <= bound) lo = mid;
        else hi = mid;
    }
    return lo;
}

std::pair<I64, I64> coordinates(I64 r, I64 s, I64 a, I64 b) {
    const I64 real = r * (r * r - 3 * s * s);
    const I64 imag = s * (3 * r * r - s * s);
    return {a * real - b * imag, a * imag + b * real};
}

using Mask = std::vector<std::vector<bool>>;

Mask local_mask(int modulus, I64 a, I64 b) {
    // Units may negate or swap coordinates. Each coordinate admits either sign.
    std::vector<bool> square(modulus);
    for (int i = 0; i < modulus; ++i) {
        int residue = i * i % modulus;
        square[residue] = square[(modulus - residue) % modulus] = true;
    }
    Mask mask(modulus, std::vector<bool>(modulus));
    for (int r = 0; r < modulus; ++r)
        for (int s = 0; s < modulus; ++s) {
            if (modulus == 64 && (r*r + s*s) % 16 != 1) continue;
            const auto [real, imag] = coordinates(r, s, a, b);
            mask[r][s] = square[std::abs(real % modulus)] && square[std::abs(imag % modulus)];
        }
    return mask;
}

std::vector<std::vector<int>> wheel_rows(I64 a, I64 b) {
    const auto m64 = local_mask(64, a, b);
    const auto m3 = local_mask(3, a, b);
    const auto m5 = local_mask(5, a, b);
    const auto m7 = local_mask(7, a, b);
    // Each row lists the surviving s residues for one r residue modulo wheel.
    std::vector<std::vector<int>> rows(wheel);
    for (int r = 0; r < wheel; ++r)
        for (int start = 0; start < 64; ++start) {
            if (!m64[r % 64][start]) continue;
            for (int s = start; s < wheel; s += 64)
                if (m3[r % 3][s % 3] && m5[r % 5][s % 5] && m7[r % 7][s % 7])
                    rows[r].push_back(s);
        }
    return rows;
}

using Bits = std::uint64_t;
using ProgressionMask = std::vector<std::vector<Bits>>;

ProgressionMask progression_mask(int p, I64 a, I64 b) {
    const auto mask = local_mask(p, a, b);
    ProgressionMask bits(p, std::vector<Bits>(p));
    for (int r = 0; r < p; ++r)
        for (int s = 0; s < p; ++s)
            for (int j = 0; j < 64; ++j)
                if (mask[r][(s + j * wheel) % p])
                    bits[r][s] |= Bits{1} << j;
    return bits;
}

int main(int argc, char** argv) {
    I64 lower = 10'000'000'000LL;
    const bool fixed_k = argc == 2 && std::string_view(argv[1]) == "--k337";
    if (fixed_k) {
        lower = 10'001;
    } else if (argc == 3 && std::string_view(argv[1]) == "--lower") {
        const std::string_view value(argv[2]);
        const auto result = std::from_chars(value.begin(), value.end(), lower);
        if (result.ec != std::errc{} || result.ptr != value.end() || lower <= 10'000 || lower > upper) {
            std::cerr << "invalid lower norm bound\n";
            return 2;
        }
    } else if (argc != 1) {
        std::cerr << "usage: check_gaussian [--k337 | --lower B]\n";
        return 2;
    }
    const I64 cap = fixed_k ? 337 : largest_cofactor(lower);
    I64 visited = 0;
    I64 representations = 0, nonprimitive = 0;
    for (I64 a = 1; a*a <= cap; ++a)
        for (I64 b = 0; b <= a; ++b) {
            const I64 k = a*a + b*b;
            if (k < 337 || k > cap || std::gcd(a, b) != 1 || !factors_are_one_mod_eight(k)) continue;
            ++representations;
            const I64 hi = largest_norm(lower, k);
            const I64 real_beta = a*a - b*b;
            for (I64 imag_beta : {I64(-2*a*b), I64(2*a*b)}) {
                auto rows = wheel_rows(real_beta, imag_beta);
                std::array<ProgressionMask, moduli.size()> masks;
                for (size_t j = 0; j < moduli.size(); ++j)
                    masks[j] = progression_mask(moduli[j], real_beta, imag_beta);
                for (I64 r = root((lower - 1) / 2) + 1; r*r <= hi; ++r) {
                    const I64 rr = r*r;
                    const I64 start = rr >= lower ? 0 : root(lower - rr - 1) + 1;
                    const I64 end = std::min(r, root(hi - rr));
                    const I64 block = start / wheel * wheel;
                    std::array<const std::vector<Bits>*, moduli.size()> active_rows;
                    for (size_t j = 0; j < moduli.size(); ++j)
                        active_rows[j] = &masks[j][r % moduli[j]];
                    for (int residue : rows[r % wheel]) {
                        I64 first = block + residue;
                        if (first < start) first += wheel;
                        if (first > end) continue;
                        const I64 count = (end - first) / wheel + 1;
                        visited += count;
                        // One bit per point in this bounded arithmetic progression.
                        Bits candidates = (Bits{1} << count) - 1;
                        for (size_t j = 0; candidates && j < moduli.size(); ++j)
                            candidates &= (*active_rows[j])[first % moduli[j]];
                        while (candidates) {
                            const I64 s = first + wheel * __builtin_ctzll(candidates);
                            candidates &= candidates - 1;
                            const auto [real, imag] = coordinates(r, s, real_beta, imag_beta);
                            const I64 x = root(std::abs(real)), y = root(std::abs(imag));
                            if (x*x != std::abs(real) || y*y != std::abs(imag)) continue;
                            std::cout << k << ' ' << rr+s*s << ' ' << x << ' ' << y << '\n';
                            if (std::gcd(x, y) == 1) return 1;
                            ++nonprimitive;
                        }
                    }
                }
            }
        }
    std::cout << "cap " << cap << ", representations " << representations << ", wheel visits "
              << visited << ", nonprimitive hits " << nonprimitive << '\n';
}
