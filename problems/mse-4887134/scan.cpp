// Screen a finite interval of N = 3*2^k+1 with exact modular tests.
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <vector>

using Integer = unsigned long;

Integer power_mod(Integer base, Integer exponent, Integer modulus) {
    Integer result = 1;
    while (exponent != 0) {
        if (exponent % 2 == 1) result = result * base % modulus;
        base = base * base % modulus;
        exponent /= 2;
    }
    return result;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const auto first = std::strtoul(argv[1], nullptr, 10);
    const auto last = std::strtoul(argv[2], nullptr, 10);
    if (first < 2 || last < first || last > 100000) return 2;
    constexpr Integer limit = 1000000;
    // The scan starts at 5 and ignores multiples of 3 throughout.
    std::vector<bool> prime(limit + 1, true);
    std::vector<Integer> divisor(last - first + 1);
    Integer excluded = 0;
    for (Integer p = 5; p <= limit; p += 2) {
        if (!prime[p] || p % 3 == 0) continue;
        for (Integer j = p*p; j <= limit; j += 2*p) prime[j] = false;
        const auto goal = ((p % 3 == 1 ? p : 2*p) - 1) / 3;
        auto x = power_mod(2, first, p);
        for (Integer k = first; k <= last; ++k) {
            if (x == goal && divisor[k-first] == 0) {
                const auto exponent = 3 * power_mod(2, k, p-1) % (p-1);
                if (power_mod(2, exponent, p) != 1) {
                    // The nontrivial residue modulo a divisor also excludes N.
                    divisor[k-first] = p;
                    ++excluded;
                }
            }
            x *= 2;
            if (x >= p) x -= p;
        }
    }
    std::cout << "Ruled out by a prime divisor: " << excluded << " of " << divisor.size() << std::endl;

    std::vector<int> verdict(divisor.size());
    #pragma omp parallel for schedule(dynamic)
    for (Integer k = first; k <= last; ++k) {
        if (divisor[k-first]) continue;
        mpz_class exponent{3}, n, residue, base{2};
        exponent <<= k;
        n = exponent + 1;
        mpz_powm(residue.get_mpz_t(), base.get_mpz_t(), exponent.get_mpz_t(), n.get_mpz_t());
        if (residue != 1) continue;

        // A residue of -1 at the half exponent is a Proth certificate.
        verdict[k-first] = -1;
        exponent >>= 1;
        const mpz_class minus_one = n - 1;
        for (int a = 3; a <= 1000; ++a) {
            base = a;
            if (mpz_jacobi(base.get_mpz_t(), n.get_mpz_t()) != -1) continue;
            mpz_powm(residue.get_mpz_t(), base.get_mpz_t(), exponent.get_mpz_t(), n.get_mpz_t());
            if (residue == minus_one) {
                verdict[k-first] = a;
                break;
            }
        }
        #pragma omp critical
        std::cout << "Fermat pass k=" << k << ", Proth witness " << verdict[k-first] << std::endl;
    }
    unsigned unresolved = 0;
    for (auto v : verdict) if (v == -1) ++unresolved;
    std::cout << "Unchecked passing cases: " << unresolved << '\n';
    return unresolved != 0;
}
