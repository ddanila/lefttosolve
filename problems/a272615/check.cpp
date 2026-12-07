#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
bool nondecreasing_digits(Word value, int base) {
    Word last = 0;
    while (value) {
        Word digit = value % base;
        if (digit < last) return false;
        last = digit;
        value /= base;
    }
    return true;
}
Word power(int base, int exponent) {
    Word result = 1;
    while (exponent--) result *= base;
    return result;
}
Word difference(Word a, Word b, Word modulus) {
    return a >= b ? a - b : a + (modulus - b);
}
int main() {
    constexpr int limit = 1'000'000, k = 26, longer = 39, first = 43;
    const Word modulus = power(3, k), second = power(3, longer);
    // Smaller exponents are checked directly before applying the fixed-width suffix.
    if (power(2, first - 1) < power(3, k - 1)) return 1;
    std::vector<Word> shortpow(limit + 1), longpow(limit + 1);
    std::unordered_map<Word, int> lookup;
    lookup.reserve(limit);
    shortpow[0] = longpow[0] = 1;
    for (int a = 1; a <= limit; ++a) {
        shortpow[a] = 2 * shortpow[a - 1] % modulus;
        longpow[a] = 2 * longpow[a - 1] % second;
        if (!lookup.emplace(shortpow[a], a).second) {
            std::cerr << "Power residues repeat before the exponent limit\n";
            return 1;
        }
    }
    std::vector<Word> suffixes;
    for (int zeros = 0; zeros <= k; ++zeros)
        for (int ones = 0; ones + zeros <= k; ++ones)
            suffixes.push_back((power(3, k) - power(3, zeros + ones)) +
                               (power(3, zeros + ones) - power(3, zeros)) / 2);
    for (int a = 2; a < first; ++a)
        for (int b = 1; b < a; ++b) {
            Word n = power(2, a) - power(2, b);
            if (nondecreasing_digits(n, 3) && nondecreasing_digits(n, 4)) {
                std::cout << n << ' ';
                if (n >= 241) return 1;
            }
        }
    std::cout << '\n';
    std::uint64_t passed = 0, remaining = 0;
    auto check = [&](int a, int b) {
        ++passed;
        if (nondecreasing_digits(difference(longpow[a], longpow[b], second), 3)) {
            ++remaining;
            std::cout << "candidate " << a << ' ' << b << '\n';
        }
    };
    // In base four, an odd exponent allows only a single leading binary one.
    for (int a = first; a <= limit; ++a) {
        if (a % 2) {
            int b = a - 1;
            Word n = difference(shortpow[a], shortpow[b], modulus);
            if (nondecreasing_digits(n, 3)) check(a, b);
        } else {
            for (Word r : suffixes) {
                auto i = lookup.find(difference(shortpow[a], r, modulus));
                if (i != lookup.end() && i->second < a) check(a, i->second);
            }
        }
    }
    std::cout << "Through exponent " << limit << ": short " << passed << ", remaining " << remaining << '\n';
    return remaining == 0 ? 0 : 1;
}
