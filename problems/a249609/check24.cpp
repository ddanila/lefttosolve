// Check column 24 of Pascal rows 2^(offset+30618000*j).
// Compile with g++ -O3 -std=c++17 -fopenmp check24.cpp -lgmpxx -lgmp.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#include <gmpxx.h>

using U = unsigned long;
static_assert(sizeof(U) >= 8);
constexpr U divisor = 147926426347074375UL;
constexpr U period = 10609137000UL;
constexpr U window = 1UL << 26;
constexpr U chunk = 1UL << 18;
constexpr U first[] = {200,206,243,271,272,290,305,323,331,332,340,
                       355,357,364,389,419,431,437,457,482,503,511};
constexpr U second[] = {180,186,208,211,262,271,274,285,341,349,352,355,
                        356,369,376,401,411,442,472,480,492,501,505,516};

// Coefficients in ascending order, before borrowing in radix 2^r.
std::array<mpz_class,25> falling() {
    std::array<mpz_class,25> c{};
    c[0] = 1;
    for (U i = 0; i < 24; ++i) {
        for (U j = i+1; j > 0; --j) c[j] = c[j-1] - i*c[j];
        c[0] *= -static_cast<long>(i);
    }
    return c;
}

struct Digit {
    bool ones;
    mpz_class tail;
};

std::array<Digit,25> digits() {
    const mpz_class radix = mpz_class(1) << 90;
    auto c = falling();
    std::array<Digit,25> a;
    int carry = 0;
    for (int i = 0; i <= 24; ++i) {
        c[i] += carry;
        carry = c[i] < 0 ? -1 : 0;
        a[i] = {bool(carry), c[i] - carry*radix};
        assert(a[i].tail >= 0 && a[i].tail < radix);
    }
    assert(carry == 0);
    return a;
}

// Independent long division, in blocks that fit in cache. No parity
// table or binary folding code from Lean is used for these operations.
struct Division {
    mpz_class input, quotient;
    U rem = 0, ones = 0;

    U feed(U width, bool bit) {
        U before = ones;
        while (width) {
            U w = std::min(width, chunk);
            input = rem + U(bit);
            input <<= w;
            if (bit) --input;
            rem = mpz_tdiv_q_ui(quotient.get_mpz_t(), input.get_mpz_t(), divisor);
            ones += mpz_popcount(quotient.get_mpz_t());
            width -= w;
        }
        return (ones - before) % 2;
    }

    void suffix(const mpz_class &tail) {
        input = rem;
        input <<= 90;
        input += tail;
        rem = mpz_tdiv_q_ui(quotient.get_mpz_t(), input.get_mpz_t(), divisor);
        ones += mpz_popcount(quotient.get_mpz_t());
    }
};

std::string check(U offset, U j, const std::array<Digit,25> &a) {
    U exponent = offset + 30618000*j;
    U width = exponent - 90;
    assert(width < 2*period);
    U shorter = std::min(width, 2*period-width);
    std::string parities((shorter + window - 1)/window, '0');
    Division exact, extra;
    U tailParity = 0;
    for (int i = 24; i >= 0; --i) {
        const auto &digit = a[i];
        U prior = exact.rem;
        Division *scan = &exact;
        if (width > period) {
            // Compute the actual quotient first. Now compute the extra
            // bits completing the second period for the Lean certificate.
            exact.feed(width, digit.ones);
            extra.rem = exact.rem;
            scan = &extra;
        }
        for (U index = parities.size(); index > 0; --index) {
            U w = std::min(window, shorter - window*(index-1));
            if (scan->feed(w, digit.ones)) {
                char &ch = parities[index-1];
                ch = (ch == '0') ? '1' : '0';
            }
        }
        if (width > period) assert(extra.rem == prior);
        U old = exact.ones;
        exact.suffix(digit.tail);
        tailParity ^= (exact.ones-old)%2;
    }
    assert(exact.rem == 0 && exact.ones % 2 == 0);
    assert(std::count(parities.begin(), parities.end(), '1')%2 == long(tailParity));
    return std::to_string(j) + " " + std::to_string(exponent) + " " +
           std::to_string(exact.ones) + " " + parities;
}

template<size_t n>
void verify(U offset, const U (&sample)[n]) {
    auto a = digits();
    std::array<std::string,n> proof;
    #pragma omp parallel for num_threads(4) schedule(dynamic)
    for (size_t j = 0; j < n; ++j) {
        proof[j] = check(offset, sample[j], a);
        #pragma omp critical
        std::cerr << "Checked " << sample[j] << '\n';
    }
    for (auto &row : proof) std::cout << row << '\n';
}

int main(int argc, char **argv) {
    if (argc == 1 || (argc == 2 && std::string(argv[1]) == "135545")) {
        verify(135545, first);
    } else if (argc == 2 && std::string(argv[1]) == "25990745") {
        verify(25990745, second);
    } else {
        std::cerr << "Usage: check24 [135545|25990745]\n";
        return 2;
    }
}
