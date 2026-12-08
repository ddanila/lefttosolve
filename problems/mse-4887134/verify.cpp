// Verify the finite data used to exclude minimum valuations through a supplied cutoff.
#include <array>
#include <charconv>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string_view>
#include <vector>

#include <gmpxx.h>

namespace {

constexpr unsigned direct_cutoff = 29;

bool require(bool condition, const char *description) {
    if (!condition) std::cerr << "Verification failed: " << description << '\n';
    return condition;
}

bool prime(unsigned long p) {
    if (p < 2) return false;
    for (unsigned long d = 2; d * d <= p; ++d)
        if (p % d == 0) return false;
    return true;
}

unsigned valuation(unsigned long value) {
    unsigned v = 0;
    while (value % 2 == 0) {
        ++v;
        value /= 2;
    }
    return v;
}

unsigned long power_mod(unsigned long base, unsigned long power, const mpz_class &modulus) {
    mpz_class result, x{base};
    mpz_powm_ui(result.get_mpz_t(), x.get_mpz_t(), power, modulus.get_mpz_t());
    return result.get_ui();
}

struct Class {
    unsigned long p;
    unsigned valuation;
    unsigned long period;
    unsigned long residue;
};

} // namespace

int main(int argc, char **argv) {
    unsigned cutoff = direct_cutoff;
    mpz_class common;
    if (argc == 1) {
        // All candidate orders at valuations up to the cutoff divide this exponent.
        const unsigned long exponent = 3UL << (cutoff - 1);
        mpz_class two, three;
        mpz_ui_pow_ui(two.get_mpz_t(), 2, exponent);
        mpz_ui_pow_ui(three.get_mpz_t(), 3, exponent);
        --two;
        --three;
        mpz_gcd(common.get_mpz_t(), two.get_mpz_t(), three.get_mpz_t());
    } else if (argc == 3) {
        const std::string_view input = argv[1];
        const auto end = input.data() + input.size();
        const auto parsed = std::from_chars(input.data(), end, cutoff);
        if (parsed.ec != std::errc{} || parsed.ptr != end || cutoff < 30 || cutoff > 33) return 2;
        if (mpz_set_str(common.get_mpz_t(), argv[2], 10) != 0 || common <= 0) return 2;
        std::cout << "Checking factor data for the supplied valuation-" << cutoff << " product.\n";
    } else {
        std::cerr << "Usage: verify [CUTOFF SPLIT_PRODUCT], with 30 <= CUTOFF <= 33\n";
        return 2;
    }

    const std::array<unsigned long, 13> factors{
        5, 7, 13, 17, 97, 193, 257, 769, 12289, 65537, 786433, 13631489, 3221225473UL,
    };
    mpz_class product{1};
    for (auto p : factors) {
        if (!require(prime(p), "gcd factor is prime")) return 1;
        product *= p;
    }
    if (!require(product == common, "complete factorization of the gcd")) return 1;
    std::cout << "gcd = " << common << '\n';

    std::vector<Class> classes;
    for (auto p : factors) {
        const auto v = valuation(p - 1);
        const auto d = 3UL << (v >= 3 ? v - 1 : v);
        if (power_mod(2, d, p) != 1 || power_mod(3, d, p) != 1) continue;

        // Walk one full cycle to find the exponents with p | 3*2^k+1.
        unsigned long x = 1, period = 0, residue = d;
        do {
            if ((3*x + 1) % p == 0) residue = period;
            x = 2*x % p;
            ++period;
        } while (x != 1);
        if (residue == d) continue;

        const mpz_class modulus = mpz_class{p} * p;
        if (!require(power_mod(2, p - 1, modulus) != 1, "candidate cannot occur squared")) return 1;
        classes.push_back({p, v, period, residue});
        std::cout << "p = " << p << " has valuation " << v << " and class "
                  << residue << " mod " << period << '\n';
    }

    for (std::size_t i = 0; i < classes.size(); ++i)
        for (std::size_t j = i + 1; j < classes.size(); ++j) {
            const auto &a = classes[i], &b = classes[j];
            if (a.valuation != b.valuation) continue;
            const auto d = std::gcd(a.period, b.period);
            if (!require(a.residue % d != b.residue % d, "equal valuations have disjoint classes"))
                return 1;
        }

    for (unsigned k = 1; k <= cutoff; ++k) {
        const unsigned long n = (3UL << k) + 1;
        if (power_mod(2, n - 1, n) == 1 && !require(prime(n), "small passing value is prime"))
            return 1;
    }
    std::cout << "Verified all finite checks through valuation " << cutoff << ".\n";
}
