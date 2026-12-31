// Independently enumerate positive perfect powers among Fibonacci sums.
// Build with c++ -std=c++17 -O3 check.cpp -lgmpxx -lgmp -o check
#include <gmpxx.h>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using Pair = std::pair<int, int>;
using Entry = std::pair<Pair, unsigned long>;

int main(int argc, char **argv) {
    const int limit = argc == 2 ? std::stoi(argv[1]) : 1000;
    if (limit < 36 || limit > 100000) return 2;
    const std::vector<Entry> expected = {
        {{0, 1}, 1}, {{0, 2}, 1}, {{3, 3}, 4}, {{1, 4}, 4}, {{2, 4}, 4},
        {{4, 5}, 8}, {{0, 6}, 8}, {{1, 6}, 9}, {{2, 6}, 9}, {{6, 6}, 16},
        {{4, 7}, 16}, {{3, 9}, 36}, {{10, 11}, 144}, {{0, 12}, 144},
        {{7, 16}, 1000}, {{4, 17}, 1600}, {{12, 36}, 14930496}
    };
    std::vector<mpz_class> fib(limit + 1);
    fib[1] = 1;
    for (int j = 2; j <= limit; j++) fib[j] = fib[j - 1] + fib[j - 2];
    mpz_class sum;
    std::uint64_t total = 0, opposite = 0;
    std::size_t next = 0;
    for (int j = 0; j <= limit; j++) {
        for (int i = 0; i <= j; i++) {
            total++;
            if (i > 0 && (i + j) % 2 == 1) opposite++;
            sum = fib[i] + fib[j];
            if (sum == 0 || !mpz_perfect_power_p(sum.get_mpz_t())) continue;
            if (next >= expected.size() || expected[next].first != Pair{i, j}
                    || sum != expected[next].second) {
                std::cerr << "Unexpected pair " << i << " " << j << " " << sum << '\n';
                return 1;
            }
            next++;
        }
    }
    if (next != expected.size() || total != (limit + 1ULL) * (limit + 2ULL) / 2
        || opposite != (limit / 2ULL) * ((limit + 1ULL) / 2)) return 1;
    std::cout << "Through index " << limit << " inclusive, " << total
              << " pairs, " << opposite << " opposite positive pairs, "
              << next << " positive power pairs matched\n";
}
