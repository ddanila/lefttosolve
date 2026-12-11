#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::uint64_t;
using Wide = __uint128_t;

// The twelve prime bases suffice throughout the unsigned 64-bit range.
constexpr std::array<Integer, 12> bases{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
constexpr Integer max_limit = 1'000'000'000'000'000'000ULL;

Integer mul_mod(Integer a, Integer b, Integer modulus) {
    return static_cast<Integer>(static_cast<Wide>(a) * b % modulus);
}

Integer pow_mod(Integer a, Integer exponent, Integer modulus) {
    Integer result = 1;
    while (exponent > 0) {
        if (exponent % 2 == 1) {
            result = mul_mod(result, a, modulus);
        }
        a = mul_mod(a, a, modulus);
        exponent /= 2;
    }
    return result;
}

bool is_prime(Integer n) {
    if (n < 2) {
        return false;
    }
    for (Integer p : bases) {
        if (n % p == 0) {
            return n == p;
        }
    }
    const int shifts = std::countr_zero(n - 1);
    const Integer odd_part = (n - 1) >> shifts;
    for (Integer base : bases) {
        Integer value = pow_mod(base, odd_part, n);
        if (value == 1) {
            continue;
        }
        for (int step = 1; step < shifts && value != n - 1; ++step) {
            value = mul_mod(value, value, n);
        }
        if (value != n - 1) {
            return false;
        }
    }
    return true;
}

void enumerate_smooth(const std::vector<Integer>& primes, std::size_t count,
                      Integer value, Integer limit, std::vector<Integer>& results) {
    if (count == 0) {
        results.push_back(value);
        return;
    }
    const Integer p = primes[count - 1];
    while (true) {
        enumerate_smooth(primes, count - 1, value, limit, results);
        if (value > limit / p) {
            return;
        }
        value *= p;
    }
}

std::vector<Integer> enumerate_prime_complete(Integer limit) {
    std::vector<Integer> primes;
    std::vector<Integer> results;
    Integer primorial = 1;
    for (Integer p = 2; p <= limit / primorial; ++p) {
        if (is_prime(p)) {
            primes.push_back(p);
            primorial *= p;
            enumerate_smooth(primes, primes.size(), primorial, limit, results);
        }
    }
    std::sort(results.begin(), results.end());
    return results;
}

Integer next_prime(Integer even) {
    Integer candidate = even + 1;
    while (!is_prime(candidate)) {
        candidate += 2;
    }
    return candidate;
}

int main(int argc, char** argv) {
    Integer limit = max_limit;
    if (argc > 2) {
        throw std::invalid_argument("usage: scan_prime_gaps [limit]");
    }
    if (argc == 2) {
        std::size_t parsed = 0;
        limit = std::stoull(argv[1], &parsed);
        if (argv[1][parsed] != '\0' || limit > max_limit) {
            throw std::invalid_argument("limit must be at most 10^18");
        }
    }

    const auto numbers = enumerate_prime_complete(limit);
    std::size_t pairs = 0;
    std::size_t triples = 0;
    std::size_t run = 1;
    for (std::size_t index = 1; index < numbers.size(); ++index) {
        const auto x = numbers[index - 1];
        const auto y = numbers[index];
        const auto prime = next_prime(x);
        if (prime > y) {
            ++pairs;
            ++run;
            if (run == 3) {
                ++triples;
            }
            std::cout << x << " " << y << " -> " << prime << "\n";
        } else {
            run = 1;
        }
    }
    std::cout << numbers.size() << " prime-complete numbers, " << pairs
              << " adjacent shared-next-prime pairs, " << triples << " runs of length >= 3\n";
}
