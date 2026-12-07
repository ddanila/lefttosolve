#include <algorithm>
#include <array>
#include <vector>
#include <charconv>
#include <string_view>
#include <limits>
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

int main(int argc, char **argv) {
    unsigned factor_limit = 0;
    unsigned sample_stride = 1;
    auto read_unsigned = [](std::string_view input, unsigned& result) {
        auto [end, error] = std::from_chars(input.data(), input.data() + input.size(), result);
        return error == std::errc{} && end == input.data() + input.size() && result > 0;
    };
    const bool profiling = argc != 1;
    if (profiling && (argc != 4 || std::string_view(argv[1]) != "--partial" ||
                      !read_unsigned(argv[2], factor_limit) ||
                      factor_limit == std::numeric_limits<unsigned>::max() ||
                      !read_unsigned(argv[3], sample_stride))) {
        std::cerr << "usage: scan_patterns [--partial FACTOR_LIMIT SAMPLE_STRIDE]\n";
        return 2;
    }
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
    std::vector<unsigned> small_primes;
    for (unsigned q=2; q<=factor_limit; ++q)
        if (std::none_of(small_primes.begin(), small_primes.end(), [q](unsigned r){return q%r==0;}))
            small_primes.push_back(q);
    mpz_t common, gcd, exponent;
    mpz_inits(common, gcd, exponent, nullptr);
    // Check Pocklington's criterion with the small-prime part of n-1.
    const auto partial_certificate = [&](Wide n) {
        Wide remaining=n-1;
        std::vector<unsigned> used;
        for (auto q : small_primes) {
            if (remaining % q) continue;
            used.push_back(q);
            do remaining/=q; while (remaining%q==0);
        }
        Wide smooth=(n-1)/remaining;
        // Compare smooth^2 with n without overflowing a 128-bit product.
        if (smooth<=n/smooth) return false;
        mpz_sub_ui(minus_one,number,1);
        for (auto a : bases) {
            mpz_set_ui(base,a);
            mpz_powm(common,base,minus_one,number);
            if (mpz_cmp_ui(common,1)!=0) return false;
            bool valid=true;
            for (auto q : used) {
                mpz_fdiv_q_ui(exponent,minus_one,q);
                mpz_powm(residue,base,exponent,number);
                mpz_sub_ui(residue,residue,1);
                mpz_gcd(gcd,residue,number);
                if (mpz_cmp_ui(gcd,1)!=0) {valid=false; break;}
            }
            if (valid) return true;
        }
        return false;
    };
    // Only the ordinary run emits the term table.
    if (!profiling) std::cout << "2 1 11\n";
    for (int length = profiling ? 11 : 3; length <= 23; length += 2) {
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
        std::array<long,10> patterns{}, zero{}, single{}, sampled{}, multi{}, certified{};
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
            if (profiling) {
                // Use a mixed hash of the class weights to sample long patterns.
                std::uint64_t hash = 14695981039346656037ull;
                for (int j=0; j<classes; ++j) {
                    hash = (hash ^ std::uint64_t(sum[j]))*1099511628211ull;
                    hash = (hash ^ std::uint64_t(sum[j] >> 64))*1099511628211ull;
                }
                hash = (hash ^ (hash >> 30)) * 0xbf58476d1ce4e5b9ull;
                hash = (hash ^ (hash >> 27)) * 0x94d049bb133111ebull;
                hash ^= hash >> 31;
                if (length > 15 && hash % sample_stride != 0) return;
                ++sampled[classes-1];
            }
            const bool divisible_by_three = std::all_of(
                sum.begin(), sum.begin() + classes, [](Wide weight) { return weight % 3 == 0; });
            if (divisible_by_three) {
                ++zero[classes-1];
                return;
            }
            Wide first=0;
            unsigned prime_count=0, proof_count=0;
            auto assignments = [&](auto&& assign, int j, unsigned used, Wide value) -> bool {
                if (j==classes) {
                    for (int p : bases)
                        if (p != 2 && p != 5 && value % p == 0) return false;
                    uint64_t words[] = {uint64_t(value>>64), uint64_t(value)};
                    mpz_import(number,2,1,sizeof(uint64_t),0,0,words);
                    if (!profiling) {
                        if (!is_prime()) return false;
                        if (first) return true;
                        first=value;
                        return false;
                    }
                    if (partial_certificate(value)) {
                        ++proof_count;
                        ++prime_count;
                    } else if (prime_count < 2 && is_prime()) {
                        ++prime_count;
                    }
                    return proof_count == 2;
                }
                for (int d=0; d<10; ++d) {
                    if (used & (1u<<d)) continue;
                    if (assign(assign,j+1,used|(1u<<d),value+d*sum[j])) return true;
                }
                return false;
            };
            for (int d : {1, 3, 7, 9})
                if (assignments(assignments,1,1u<<d,d*sum[0])) {
                    if (profiling) {
                        ++certified[classes-1];
                        ++multi[classes-1];
                    }
                    return;
                }
            if (profiling && prime_count >= 2) {
                ++multi[classes-1];
                return;
            }
            if (profiling ? prime_count == 0 : first == 0) {
                ++zero[classes-1];
                return;
            }
            ++single[classes-1];
            if (!profiling) std::cout << length << ' ' << classes << ' ' << decimal(first) << '\n';
        };
        visit(visit,1,1);
        for (int k=1; k<=std::min(half,10); ++k) {
            std::cerr << length << " digits, classes " << k << ", patterns " << patterns[k-1];
            if (profiling)
                std::cerr << ", sampled " << sampled[k-1] << ", multi " << multi[k-1]
                          << ", certified " << certified[k-1];
            std::cerr << ", zero " << zero[k-1] << ", singletons " << single[k-1] << std::endl;
        }
        std::cout.flush();
    }
    mpz_clears(number, minus_one, odd, residue, base, common, gcd, exponent, nullptr);
}
