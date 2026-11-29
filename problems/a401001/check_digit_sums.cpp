#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr std::int32_t limit = 100'000'000;
    // For b <= sqrt(limit), at most 27 digits each contribute < b.
    constexpr int max_sum = 27 * 10'000;
    std::vector<bool> prime(max_sum + 1, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p * p <= max_sum; ++p) {
        if (prime[p]) {
            for (int m = p * p; m <= max_sum; m += p) {
                prime[m] = false;
            }
        }
    }

    const std::vector<int> expected{1, 2, 3, 4, 8, 16, 64, 114, 190, 204,
                                    294, 366, 378, 390, 554, 1470, 1650};
    std::vector<int> exceptions;
    int largest_first_base = 0;
    int first_at_largest = 0;
    for (int n = 1; n <= limit; ++n) {
        int base = 2;
        for (; base * base <= n; ++base) {
            int sum = 0;
            for (int remaining = n; remaining > 0; remaining /= base) {
                sum += remaining % base;
            }
            if (prime[sum]) {
                break;
            }
        }
        if (base * base > n) {
            if (n > expected.back()) {
                std::cerr << "Counterexample: " << n << '\n';
                return 1;
            }
            exceptions.push_back(n);
        } else if (base > largest_first_base) {
            largest_first_base = base;
            first_at_largest = n;
        }
    }
    if (exceptions != expected) {
        std::cerr << "Unexpected exceptions in the published range\n";
        return 1;
    }
    std::cout << "Verified all inputs through " << limit << '\n'
              << "Largest least witnessing base: " << largest_first_base
              << ", first attained at " << first_at_largest << '\n';
}
