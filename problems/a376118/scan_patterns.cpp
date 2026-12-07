#include <algorithm>
#include <array>
#include <cstdint>
#include <gmp.h>
#include <iostream>
#include <string>

using Wide = unsigned __int128;


std::string decimal(Wide n) {
    std::string digits;
    do {
        digits.insert(digits.begin(), '0' + n % 10);
        n /= 10;
    } while (n);
    return digits;
}

int main() {
    mpz_t number;
    mpz_init(number);
    mpz_t minus_one, odd, residue, base;
    mpz_inits(minus_one, odd, residue, base, nullptr);
    // Every tested integer is greater than 37 and below 10^23. The first
    // twelve prime bases suffice below Sorenson and Webster's threshold.
    const std::array bases{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    const auto is_prime = [&] {
        mpz_sub_ui(minus_one, number, 1);
        auto twos = mpz_scan1(minus_one, 0);
        mpz_fdiv_q_2exp(odd, minus_one, twos);
        for (int a : bases) {
            mpz_set_ui(base, a);
            mpz_powm(residue, base, odd, number);
            if (mpz_cmp_ui(residue, 1) == 0) continue;
            unsigned long i = 1;
            while (mpz_cmp(residue, minus_one) != 0 && i < twos) {
                mpz_mul(residue, residue, residue);
                mpz_mod(residue, residue, number);
                ++i;
            }
            if (mpz_cmp(residue, minus_one) != 0) return false;
        }
        return true;
    };
    // The one-digit primes share a pattern. All even-length palindromes
    // are divisible by 11, and 11 itself is the unique two-digit term.
    std::cout << "2 1 11\n";
    for (int length = 3; length <= 23; length += 2) {
        int half = (length+1)/2;
        std::array<Wide, 24> pow10{1};
        for (int i = 1; i < length; ++i) pow10[i] = 10*pow10[i-1];
        std::array<Wide, 12> weights{};
        for (int i = 0; i < half; ++i)
            weights[i] = pow10[length-1-i] + (i == length-1-i ? 0 : pow10[i]);
        // A restricted-growth string labels a new class with the next
        // unused label. Its class weights determine every digit assignment.
        std::array<Wide, 10> sum{};
        sum[0] = weights[0];
        std::array<long,10> patterns{}, zero{}, single{};
        auto visit = [&](auto&& recurse, int i, int classes) -> void {
            if (i < half) {
                for (int d=0; d<10 && d<=classes; ++d) {
                    sum[d] += weights[i];
                    recurse(recurse,i+1,classes+(d==classes));
                    sum[d] -= weights[i];
                }
                return;
            }
            ++patterns[classes-1];
            const bool divisible_by_three = std::all_of(
                sum.begin(), sum.begin() + classes, [](Wide weight) { return weight % 3 == 0; });
            if (divisible_by_three) {
                ++zero[classes-1];
                return;
            }
            Wide first=0;
            auto assignments = [&](auto&& assign, int j, unsigned used, Wide value) -> bool {
                if (j==classes) {
                    for (int p : bases)
                        if (p != 2 && p != 5 && value % p == 0) return false;
                    uint64_t words[] = {uint64_t(value>>64), uint64_t(value)};
                    mpz_import(number,2,1,sizeof(uint64_t),0,0,words);
                    if (!is_prime()) return false;
                    if (first) return true;
                    first=value;
                    return false;
                }
                for (int d=0; d<10; ++d) {
                    if (used & (1u<<d)) continue;
                    if (assign(assign,j+1,used|(1u<<d),value+d*sum[j])) return true;
                }
                return false;
            };
            for (int d : {1, 3, 7, 9})
                if (assignments(assignments,1,1u<<d,d*sum[0])) return;
            if (!first) {
                ++zero[classes-1];
                return;
            }
            ++single[classes-1];
            std::cout << length << ' ' << classes << ' ' << decimal(first) << '\n';
        };
        visit(visit,1,1);
        for (int k=1; k<=std::min(half,10); ++k)
            std::cerr << length << " digits, classes " << k << ", patterns " << patterns[k-1]
                      << ", zero " << zero[k-1] << ", singletons " << single[k-1] << std::endl;
        std::cout.flush();
    }
    mpz_clears(number, minus_one, odd, residue, base, nullptr);
}
