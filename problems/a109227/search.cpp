#include <gmpxx.h>
#include <iostream>
#include <vector>

int main() {
    constexpr int limit = 8000;
    std::vector<bool> composite(limit+1);
    mpz_class x = 0, primorial = 1;
    int n = 0, matched = 0, factors = 0, fermat = 0;
    for (int p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        for (int j = p*p; j <= limit; j += p) composite[j] = true;
        primorial *= p;
    }
    for (int p = 2; p <= limit; ++p) {
        x *= 10;
        if (composite[p]) continue;
        ++x;
        ++n;
        if (n <= 168) {
            int idx;
            mpz_class expected;
            if (!(std::cin >> idx >> expected) || idx != n || x != expected) return 2;
            ++matched;
        }
        if (n == 1) continue;
        mpz_class g, residue, exponent = x-1, base = 2;
        mpz_gcd(g.get_mpz_t(), x.get_mpz_t(), primorial.get_mpz_t());
        if (g > 1 && g < x) {
            ++factors;
            continue;
        }
        mpz_powm(residue.get_mpz_t(), base.get_mpz_t(), exponent.get_mpz_t(), x.get_mpz_t());
        if (residue != 1) ++fermat;
        else std::cout << "survivor " << n << " ending at " << p << std::endl;
    }
    std::cout << n << " terms, " << matched << " matched, " << factors
              << " proper gcds, " << fermat << " Fermat failures\n";
}
