#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Wide = __uint128_t;

// The floating estimate is only a starting point. The integer tests determine the result.
std::uint64_t integer_sqrt(Wide value) {
    auto root = static_cast<std::uint64_t>(std::sqrt(static_cast<long double>(value)));
    while (Wide(root) * root > value) {
        --root;
    }
    while (Wide(root + 1) * (root + 1) <= value) {
        ++root;
    }
    return root;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        std::cerr << "usage: check_collisions MAXIMUM_MINIMUM\n";
        return 2;
    }
    std::uint64_t limit;
    try {
        std::size_t end;
        limit = std::stoull(argv[1], &end);
        if (argv[1][end] != '\0' || limit < 2 || limit > 10000) {
            throw std::invalid_argument("out of range");
        }
    } catch (const std::exception &) {
        std::cerr << "maximum minimum must be an integer from 2 through 10000\n";
        return 2;
    }

    std::uint64_t checked = 0;
    for (std::uint64_t a = 2; a <= limit; a += 2) {
        std::uint64_t A = a * a - 1;
        // Sort each pair and put the smaller minimum first. Equal minima cancel.
        for (std::uint64_t c = a + 2; c * c <= 2 * A; c += 2) {
            std::uint64_t C = c * c - 1;
            std::uint64_t delta = C - A;
            std::uint64_t K = A * C;
            std::uint64_t max_D = (K - 1) / delta;
            for (std::uint64_t d = c; d * d - 1 <= max_D; d += 2) {
                ++checked;
                std::uint64_t D = d * d - 1;
                // The reciprocal-sum equation is B * (K - delta * D) = K * D.
                std::uint64_t denominator = K - delta * D;
                Wide numerator = Wide(K) * D;
                if (numerator % denominator != 0) {
                    continue;
                }
                Wide b_squared = numerator / denominator + 1;
                std::uint64_t b = integer_sqrt(b_squared);
                if (b % 2 == 0 && Wide(b) * b == b_squared) {
                    std::cout << "collision: " << a << ' ' << b << " and "
                              << c << ' ' << d << '\n';
                    return 1;
                }
            }
        }
    }

    std::cout << "checked " << checked << " pairs through minimum " << limit
              << "; no collision\n";
}
