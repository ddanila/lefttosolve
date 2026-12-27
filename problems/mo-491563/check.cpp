// Check the first two base-p blocks at each prime, as in the Lean proof.
// Build the coefficients by polynomial multiplication and classify by
// listing all squares. Neither the recurrence nor Euler's test is needed.
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <utility>

using Word = std::uint64_t;
using Bits = std::vector<Word>;
using std::size_t;

struct Test {
    unsigned p, period = 1;
    std::vector<int> sign;
    Bits plus, minus;

    Test(unsigned p, unsigned k) : p(p), sign(p) {
        assert(p >= 5 && p <= 251);
        for (unsigned i = 2; i < p; ++i) assert(p % i);
        for (unsigned j = 0; j < k; ++j) period *= p;
        std::vector<int> value(p, -1), a(2 * p + 1);
        for (unsigned i = 1; i < p; ++i) value[i * i % p] = 1;
        value[0] = 0;
        a[0] = 1;
        for (unsigned d = 0; d < p; ++d) {
            sign[d] = value[a[d]];
            for (unsigned j = 2 * d + 2; j > 0; --j)
                a[j] = (a[j] + a[j - 1] + (j > 1 ? a[j - 2] : 0)) % p;
        }
        plus.resize(period / 64 + 2);
        minus.resize(plus.size());
        for (unsigned i = 0; i < period; ++i) {
            int s = character(i);
            if (s) (s > 0 ? plus : minus)[i / 64] |= Word(1) << (i % 64);
        }
    }

    int character(Word n) const {
        int s = 1;
        while (n && s) {
            s *= sign[n % p];
            n /= p;
        }
        return s;
    }

    // Clear the negative products starting at bit dst, from offset src
    // of a low-digit block. Its padding and the window padding are zero.
    void erase(Bits &a, unsigned width, Word high, unsigned src, unsigned dst) const {
        if (dst >= width) return;
        int s = character(high);
        if (!s) return;
        const Bits &bits = s < 0 ? plus : minus;
        unsigned r = src % 64, l = dst % 64;
        assert(!r || !l);
        unsigned len = std::min(width - dst, period - src);
        const Word *x = &bits[src / 64];
        Word *y = &a[dst / 64];
        if (r) {
            for (unsigned j = 0; j < len; j += 64, ++x)
                *y++ &= ~((x[0] >> r) | (x[1] << (64 - r)));
        } else if (l) {
            for (unsigned j = 0; j < len; j += 64, ++x, ++y) {
                y[0] &= ~(*x << l);
                y[1] &= ~(*x >> (64 - l));
            }
        } else {
            for (unsigned j = 0; j < len; j += 64)
                *y++ &= ~*x++;
        }
    }

    void filter(Bits &a, unsigned width, Word n) const {
        unsigned r = n % period;
        erase(a, width, n / period, r, 0);
        erase(a, width, n / period + 1, 0, period - r);
    }
};

static std::vector<Test> prime_tests() {
    std::vector<Test> tests;
    for (unsigned p = 5; p <= 251; ++p) {
        bool prime = true;
        for (unsigned d = 2; d * d <= p; ++d)
            if (p % d == 0) prime = false;
        if (prime) tests.emplace_back(p, 0);
    }
    return tests;
}

// Enumerate ternary words in binary order, bypassing packed windows.
static int check_ternary() {
    constexpr Word lo = (1u << 25) + (1u << 23) + (1u << 21);
    constexpr Word hi = 1u << 26;
    const auto tests = prime_tests();
    Word count = 0, missing = 0, hardest = 0;
    unsigned largest = 0;
    for (Word m = lo; m < hi; ++m) {
        Word n = 0;
        for (int j = 25; j >= 0; --j)
            n = 3 * n + ((m >> j) & 1);
        assert(n >= 847288609443 && n < 2541865828329);
        auto it = std::find_if(tests.begin(), tests.end(),
                               [n](const Test &t){return t.character(n) < 0;});
        if (it == tests.end()) {
            if (missing++ < 10) std::cerr << "unresolved " << n << '\n';
        } else {
            if (it->p > largest) {
                largest = it->p;
                hardest = n;
            }
            ++count;
        }
    }
    std::cout << "binary codes [" << lo << ", " << hi << "), " << count
              << " witnesses, " << missing << " unresolved\n"
              << "largest first witness " << largest << " at n = " << hardest << '\n';
    return missing != 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "ternary") return check_ternary();
    if (argc != 2 || (std::string(argv[1]) != "1" && std::string(argv[1]) != "early")) {
        std::cerr << "usage: check 1|early|ternary\n";
        return 2;
    }
    const Word length = 13947137604;
    const Word lo = std::string(argv[1]) == "early" ? 31381059609 : 59275334817;
    const Word hi = lo + length;
    constexpr unsigned width = 1062882;
    const Word first = lo / width, stop = (hi + width - 1) / width;
    std::vector<Test> tests;
    for (auto [p, k] : std::vector<std::pair<unsigned, unsigned>>{
        {31,4}, {97,3}, {101,3}, {103,3}, {29,4}, {89,3}, {11,6}, {107,3},
        {37,4}, {109,3}, {5,9}, {113,3}, {127,3}, {83,3}, {137,3}, {139,3},
        {131,3}, {149,3}, {151,3}, {79,3}})
        tests.emplace_back(p, k);
    const auto extra = prime_tests();

    Bits a((width + 63) / 64 + 1);
    Word individuals = 0, missing = 0, worst = 0;
    for (Word i = first; i < stop; ++i) {
        std::fill(a.begin(), a.end() - 1, ~Word(0));
        a[width / 64] = (Word(1) << (width % 64)) - 1;
        for (const Test &t : tests) t.filter(a, width, i * width);
        Word count = 0;
        for (size_t j = 0; j < a.size(); ++j) {
            for (Word w = a[j]; w; w &= w - 1) {
                Word n = i * width + 64 * j + std::countr_zero(w);
                assert(n < (i + 1) * width);
                ++count;
                if (std::none_of(extra.begin(), extra.end(),
                                 [n](const Test &t){return t.character(n) < 0;})) {
                    if (missing++ < 10) std::cerr << "unresolved " << n << '\n';
                }
            }
        }
        individuals += count;
        worst = std::max(worst, count);
    }
    std::cout << "target [" << lo << ", " << hi << "), " << hi - lo << " indices\n"
              << "checked [" << first * width << ", " << stop * width << "), "
              << stop - first << " windows\n"
              << individuals << " individual tests, at most " << worst
              << " per window, " << missing << " unresolved\n";
    return missing != 0;
}
