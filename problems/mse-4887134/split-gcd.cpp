#include <array>
#include <charconv>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <string_view>

std::array<mpz_class,4> factors(unsigned long base, unsigned long exponent) {
    mpz_class x, x2;
    mpz_ui_pow_ui(x.get_mpz_t(), base, exponent);
    x2 = x * x;
    return {x - 1, x2 + x + 1, x + 1, x2 - x + 1};
}

int main(int argc, char **argv) {
    if (argc != 4) {
        std::cerr << "Usage: split-gcd V PRIOR full|filtered\n";
        return 2;
    }
    const std::string_view input = argv[1], mode = argv[3];
    unsigned v;
    const auto end = input.data() + input.size();
    const auto parsed = std::from_chars(input.data(), end, v);
    if (parsed.ec != std::errc{} || parsed.ptr != end || v < 4 || v > 32 ||
        (mode != "full" && mode != "filtered")) return 2;
    mpz_class prior;
    if (mpz_set_str(prior.get_mpz_t(), argv[2], 10) != 0 || prior <= 0) return 2;
    const unsigned long exponent = 1UL << (v - 2);
    const auto a = factors(2, exponent);
    const auto b = factors(3, exponent);
    // A prime common to the two products is neither 2 nor 3. At such a
    // prime the four factors on each side are mutually exclusive.
    constexpr std::array<unsigned,4> order{1, 3, 2, 6};
    std::array<mpz_class,16> gcd;
    for (auto &value : gcd) value = 1;
    #pragma omp parallel for schedule(dynamic)
    for (unsigned i = 0; i < gcd.size(); ++i) {
        const unsigned row = i / 4, col = i % 4;
        // The first two factors on each side make the previous product.
        if (row < 2 && col < 2) continue;
        // For a genuine factor the order of 3^exponent divides that of
        // 2^exponent, because 3 = -2^(-k) and the exponent is even.
        if (mode == "filtered" && order[row] % order[col] != 0) continue;
        if (mode == "filtered" && row == 3 && (col == 1 || col == 3)) {
            // Modulo A^2-A+1, the quadratic in B factors into two
            // linear expressions. Their common prime factors divide 3,
            // which does not divide the original polynomial in B.
            const mpz_class A = a[0] + 1, B = b[0] + 1;
            mpz_class left = B - A, right = B + A;
            if (col == 1) ++left;
            else --right;
            mpz_class second;
            mpz_gcd(gcd[i].get_mpz_t(), a[row].get_mpz_t(), left.get_mpz_t());
            mpz_gcd(second.get_mpz_t(), a[row].get_mpz_t(), right.get_mpz_t());
            gcd[i] *= second;
        } else {
            mpz_gcd(gcd[i].get_mpz_t(), a[row].get_mpz_t(), b[col].get_mpz_t());
        }
        #pragma omp critical
        std::cout << row << ' ' << col << ' ' << gcd[i] << std::endl;
    }
    for (const auto &value : gcd) prior *= value;
    std::cout << mode << ' ' << v << ' ' << prior << '\n';
}
