// Verify the larger square-modulus tables. See README.md for the argument.
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr std::uint32_t sieve_limit = 2'500'000'000;
    constexpr std::uint32_t first_base = 317;
    constexpr std::uint32_t last_base = 2500;
    std::vector<bool> composite(sieve_limit / 2);
    for (std::uint32_t p = 3; p <= sieve_limit / p; p += 2) {
        if (!composite[p / 2]) {
            for (std::uint32_t n = p * p; n < sieve_limit; n += 2 * p) {
                composite[n / 2] = true;
            }
        }
    }

    std::vector<std::uint32_t> primes{2};
    for (std::uint32_t p = 3; p < sieve_limit; p += 2) {
        if (!composite[p / 2]) {
            primes.push_back(p);
        }
    }

    // Already 37# exceeds the sieve bound plus 2500 squared.
    std::uint64_t small_primorial = 1;
    for (const auto p : primes) {
        if (p > 37) {
            break;
        }
        small_primorial *= p;
    }
    if (small_primorial <= sieve_limit + last_base * last_base) {
        return 1;
    }

    std::size_t covered_bases = 0;
    std::uint32_t highest_base = 0;
    std::uint32_t largest_representative = 0;
    for (const auto q : primes) {
        if (q < first_base) {
            continue;
        }
        if (q > last_base) {
            break;
        }
        const auto modulus = q * q;
        auto remaining = modulus - q;
        std::vector<bool> seen(modulus);
        for (const auto p : primes) {
            if (p == q) {
                continue;
            }
            const auto residue = p % modulus;
            if (!seen[residue]) {
                seen[residue] = true;
                if (--remaining == 0) {
                    if (p > largest_representative) {
                        largest_representative = p;
                    }
                    break;
                }
            }
        }
        if (remaining != 0) {
            std::cerr << "Missing " << remaining << " classes for " << q << '\n';
            return 1;
        }
        ++covered_bases;
        highest_base = q;
    }
    std::cout << "Covered " << covered_bases << " prime bases through " << highest_base
              << "; largest least representative " << largest_representative << '\n';
}
