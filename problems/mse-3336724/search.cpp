#include <gmpxx.h>
#include <cassert>
#include <iostream>

int main() {
    const mpz_class base = 3, limit("1000000000000000000");
    unsigned long tested = 0, first_pass = 0;
    for (mpz_class s = 2; s*s*s <= limit; ++s) {
        const mpz_class h = s*s;
        mpz_class c = s, k = s*h;
        while (k <= limit) {
            const mpz_class d = h*k-c;
            const mpz_class a = k*c+1, b = k*d+1;
            const mpz_class exponent = k*k*k*k;
            assert(c > 0 && c < k && k < d && a*b == exponent+1);
            ++tested;
            mpz_class residue;
            mpz_powm(residue.get_mpz_t(), base.get_mpz_t(), exponent.get_mpz_t(), a.get_mpz_t());
            if (residue == 1) {
                ++first_pass;
                const mpz_class modulus = exponent+1;
                mpz_powm(residue.get_mpz_t(), base.get_mpz_t(), exponent.get_mpz_t(), modulus.get_mpz_t());
                if (residue == 1) {
                    std::cout << "witness " << k << " factors " << a << " " << b << '\n';
                    return 0;
                }
            }
            c = k;
            k = d;
        }
    }
    std::cout << tested << " factorizations, " << first_pass << " pass modulo the smaller factor, none pass in full\n";
}
