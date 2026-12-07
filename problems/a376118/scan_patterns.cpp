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
    const std::string_view mode = argc > 1 ? argv[1] : "";
    const bool profiling = argc != 1;
    const bool hybrid = mode == "--hybrid";
    if (profiling && (argc != 4 || (mode != "--partial" && !hybrid) ||
                      !read_unsigned(argv[2], factor_limit) ||
                      factor_limit == std::numeric_limits<unsigned>::max() ||
                      !read_unsigned(argv[3], sample_stride))) {
        std::cerr << "usage: scan_patterns [--partial|--hybrid FACTOR_LIMIT SAMPLE_STRIDE]\n";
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
        if (hybrid && !mpz_probab_prime_p(number, 1)) return false;
        Wide remaining=n-1;
        Wide smooth=1;
        std::vector<unsigned> used;
        for (auto q : small_primes) {
            if (remaining % q) continue;
            used.push_back(q);
            do {
                remaining /= q;
                smooth *= q;
            } while (remaining % q == 0);
            if (hybrid && smooth > n / smooth) break;
        }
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
    const auto set_wide = [](mpz_ptr z, Wide value) {
        uint64_t words[] = {uint64_t(value >> 64), uint64_t(value)};
        mpz_import(z, 2, 1, sizeof(uint64_t), 0, 0, words);
    };
    const auto get_wide = [](mpz_srcptr z) {
        uint64_t words[2]{};
        size_t count = 0;
        mpz_export(words, &count, -1, sizeof(uint64_t), 0, 0, z);
        return (Wide(words[1]) << 64) | words[0];
    };
    struct Big {
        mpz_t v;
        Big() { mpz_init(v); }
        ~Big() { mpz_clear(v); }
        Big(const Big&) = delete;
        Big& operator=(const Big&) = delete;
    };
    // A bounded split search. Its result is used only after exact divisibility checks.
    const auto split_composite = [&](Wide n) -> Wide {
        Big m, x, y, d, product, diff;
        set_wide(m.v, n);
        for (unsigned c : {1, 3, 5}) {
            mpz_set_ui(x.v, 2);
            mpz_set(y.v, x.v);
            const auto advance = [&](mpz_ptr z) {
                mpz_mul(z, z, z);
                mpz_add_ui(z, z, c);
                mpz_mod(z, z, m.v);
            };
            for (unsigned batch=0; batch<1024; ++batch) {
                mpz_set_ui(product.v, 1);
                for (unsigned j=0; j<32; ++j) {
                    advance(x.v);
                    advance(y.v);
                    advance(y.v);
                    mpz_sub(diff.v, x.v, y.v);
                    mpz_mul(product.v, product.v, diff.v);
                    mpz_mod(product.v, product.v, m.v);
                }
                mpz_gcd(d.v, product.v, m.v);
                if (mpz_cmp(d.v, m.v) == 0) break;
                if (mpz_cmp_ui(d.v, 1) != 0) return get_wide(d.v);
            }
        }
        return 0;
    };
    // The probable-prime check only rejects candidates. Acceptance always uses Pocklington.
    const auto prove_prime = [&](auto&& recurse, Wide n, int depth) -> bool {
        if (n <= factor_limit)
            return std::binary_search(small_primes.begin(), small_primes.end(), unsigned(n));
        if (depth == 0) return false;
        Big candidate, predecessor, base_n, e, r, divisor, g;
        set_wide(candidate.v, n);
        if (!mpz_probab_prime_p(candidate.v, 12)) return false;
        Wide remainder = n - 1;
        Wide known = 1;
        std::vector<Wide> factors;
        const auto add_known = [&](Wide q) {
            if (std::find(factors.begin(), factors.end(), q) == factors.end())
                factors.push_back(q);
            do {
                remainder /= q;
                known *= q;
            } while (remainder % q == 0);
        };
        for (auto q : small_primes) {
            if (remainder % q == 0) add_known(q);
            if (known > n / known) break;
        }
        const auto cover = [&](auto&& split, Wide m, int fuel) -> void {
            if (m == 1 || known > n / known || fuel == 0) return;
            if (recurse(recurse, m, depth-1)) {
                if (remainder % m == 0) add_known(m);
                return;
            }
            Big probable;
            set_wide(probable.v, m);
            if (mpz_probab_prime_p(probable.v, 12)) return;
            Wide d = split_composite(m);
            if (d > 1 && d < m && m % d == 0) {
                split(split, d, fuel-1);
                split(split, m/d, fuel-1);
            }
        };
        cover(cover, remainder, 8);
        if (known <= n / known) return false;
        mpz_sub_ui(predecessor.v, candidate.v, 1);
        for (unsigned a = 2; a <= 100; ++a) {
            mpz_set_ui(base_n.v, a);
            mpz_powm(r.v, base_n.v, predecessor.v, candidate.v);
            if (mpz_cmp_ui(r.v, 1) != 0) return false;
            bool valid = true;
            for (auto q : factors) {
                set_wide(divisor.v, q);
                mpz_divexact(e.v, predecessor.v, divisor.v);
                mpz_powm(r.v, base_n.v, e.v, candidate.v);
                mpz_sub_ui(r.v, r.v, 1);
                mpz_gcd(g.v, r.v, candidate.v);
                if (mpz_cmp_ui(g.v, 1) != 0) {
                    valid = false;
                    break;
                }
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
                    if (partial_certificate(value) ||
                        (hybrid && classes <= 4 && prove_prime(prove_prime, value, 18))) {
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
