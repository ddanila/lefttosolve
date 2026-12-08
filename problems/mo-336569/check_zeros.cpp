#include <charconv>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string_view>
#include <vector>

int main(int argc, char** argv) {
    unsigned limit = 0;
    const std::string_view input = argc == 2 ? argv[1] : "";
    const auto parsed = std::from_chars(input.data(), input.data() + input.size(), limit);
    if (parsed.ec != std::errc{} || parsed.ptr != input.data() + input.size() ||
        limit == 0 || limit > 100'000'000) {
        std::cerr << "Usage: check-zeros LIMIT (1 to 100000000)\n";
        return 2;
    }

    std::vector<unsigned> least_prime(limit + 1), phi(limit + 1), primes;
    std::vector<std::int8_t> mu(limit + 1);
    mu[1] = 1;
    phi[1] = 1;
    for (unsigned n = 2; n <= limit; ++n) {
        if (least_prime[n] == 0) {
            least_prime[n] = n;
            phi[n] = n - 1;
            mu[n] = -1;
            primes.push_back(n);
        }
        for (unsigned p : primes) {
            if (p > limit / n) {
                break;
            }
            const unsigned product = p * n;
            least_prime[product] = p;
            if (least_prime[n] == p) {
                phi[product] = p * phi[n];
                break;
            }
            phi[product] = (p - 1) * phi[n];
            mu[product] = -mu[n];
        }
    }

    std::vector<std::int64_t> sum(limit + 1);
    for (unsigned d = 1; d <= limit / 2; ++d) {
        if (mu[d] == 0) {
            continue;
        }
        const std::int64_t coefficient = std::int64_t(mu[d]) * phi[d];
        std::int64_t restricted = 0;
        // For n=d(k+1), the strict upper endpoint after dividing by d is k+1.
        for (unsigned k = 1, n = 2 * d; n <= limit; ++k, n += d) {
            if (mu[k] != 0 && std::gcd(k, d) == 1) {
                restricted += mu[k];
            }
            sum[n] += coefficient * restricted;
        }
    }

    unsigned zeros = 0;
    unsigned last_zero = 0;
    unsigned semiprime_zeros = 0;
    unsigned semiprime_exceptions = 0;
    for (unsigned n = 1; n <= limit; ++n) {
        if (sum[n] != 0) {
            continue;
        }
        ++zeros;
        last_zero = n;
        const unsigned p = least_prime[n];
        if (p == 0) {
            continue;
        }
        const unsigned q = n / p;
        if (p >= q || least_prime[q] != q) {
            continue;
        }
        ++semiprime_zeros;
        // At a prime p, the strict-endpoint sum is M(p-1).
        if (sum[p] != 0) {
            ++semiprime_exceptions;
            std::cout << "Semiprime exception: " << n << " = " << p << " * " << q
                      << ", M(p-1) = " << sum[p] << '\n';
        }
    }
    std::cout << "Limit: " << limit << "\nZeros: " << zeros
              << "\nLast zero: " << last_zero
              << "\nDistinct-prime semiprime zeros: " << semiprime_zeros
              << "\nSemiprime exceptions: " << semiprime_exceptions << '\n';
}
