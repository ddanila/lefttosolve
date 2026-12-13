// Test the stronger, bounded multiplier condition. Exit 1 at the first failure.
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr std::uint64_t limit = 20'000'000;
    std::vector<bool> composite(limit + 1);
    for (std::uint64_t i = 2; i * i <= limit; ++i) {
        if (composite[i]) continue;
        for (auto j = i * i; j <= limit; j += i) composite[j] = true;
    }

    std::uint64_t count = 0, largest = 0, at = 0;
    for (std::uint64_t p = 5; p <= limit; p += 2) {
        if (composite[p]) continue;
        // An odd fibbinary product is 1 mod 4, so m must equal p mod 4.
        std::uint64_t m = p % 4;
        for (; m < p; m += 4) {
            const auto n = p * m;  // below 4 * 10^14
            if ((n & (n >> 1)) == 0) break;
        }
        if (m >= p) {
            std::cerr << "No smaller multiplier for " << p << '\n';
            return 1;
        }
        if (m > largest) {
            largest = m;
            at = p;
        }
        ++count;
    }
    std::cout << count << " primes checked. Largest least multiplier "
              << largest << " at " << at << '\n';
}
