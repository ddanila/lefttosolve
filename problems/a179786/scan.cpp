// g++ -O3 scan.cpp -lgmp -o scan
#include <gmp.h>
#include <cstdio>

int main() {
    mpz_t power, root, gap, best;
    mpz_inits(power, root, gap, best, nullptr);
    for (unsigned long x = 1000000000; x >= 2; --x) {
        mpz_ui_pow_ui(power, x, 7);
        mpz_sqrtrem(root, gap, power);
        // A zero remainder is equivalent to x being a square.
        if (mpz_sgn(gap) && (!mpz_sgn(best) || mpz_cmp(gap, best) < 0)) {
            mpz_set(best, gap);
            gmp_printf("%lu %Zd %Zd\n", x, root, best);
            std::fflush(stdout);
        }
    }
    mpz_clears(power, root, gap, best, nullptr);
}
