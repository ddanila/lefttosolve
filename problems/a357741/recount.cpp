// Independent second check. Count unordered prime pairs p <= q directly,
// with pi(x/p) supplied by a segmented Eratosthenes sieve (libprimesieve).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>
#include <primesieve.hpp>

using Integer = std::uint64_t;
struct Query { Integer stop; std::size_t row; Integer count; };

int main() {
    constexpr Integer limit = 1000000000000;
    constexpr Integer threshold = 1000000000;
    constexpr int workers = 4;
    primesieve::set_num_threads(1);
    std::vector<std::uint32_t> primes;
    primesieve::generate_primes(threshold, &primes);

    std::vector<Integer> arguments, expected, actual;
    std::vector<Query> queries;
    Integer x, rank;
    while (std::cin >> x) {
        if (!(std::cin >> rank) || x < 4 || x > limit ||
            (!arguments.empty() && arguments.back() >= x)) return 2;
        const std::size_t row = arguments.size();
        arguments.push_back(x);
        expected.push_back(rank);
        Integer total = 0;
        for (std::size_t j = 0; j < primes.size(); ++j) {
            const Integer p = primes[j];
            if (p * p > x) break;
            const Integer stop = x / p;
            if (stop > threshold) {
                queries.push_back({stop, row, 0});
                total += primes.size() - j;
            } else {
                const auto begin = primes.begin() + j;
                total += std::upper_bound(begin, primes.end(), stop) - begin;
            }
        }
        actual.push_back(total);
    }
    if (!std::cin.eof() || arguments.size() != 1546 || arguments.back() != limit) return 2;

    // Count each disjoint interval once. Add intermediate cuts to balance
    // the long intervals even when there are few queries near the cutoff.
    constexpr Integer stride = 1000000000;
    for (Integer stop = threshold + stride; stop < limit / 2; stop += stride)
        queries.push_back({stop, arguments.size(), 0});
    std::sort(queries.begin(), queries.end(), [](const Query& a, const Query& b) {
        return a.stop < b.stop;
    });
    std::vector<std::thread> pool;
    for (int id = 0; id < workers; ++id) {
        pool.emplace_back([&, id] {
            for (std::size_t j = id; j < queries.size(); j += workers) {
                const Integer a = j ? queries[j - 1].stop : threshold;
                const Integer b = queries[j].stop;
                if (a < b) queries[j].count = primesieve::count_primes(a + 1, b);
            }
        });
    }
    for (auto& th : pool) th.join();
    Integer cumulative = 0;
    for (const Query& query : queries) {
        cumulative += query.count;
        if (query.row < actual.size()) actual[query.row] += cumulative;
    }
    for (std::size_t j = 0; j < actual.size(); ++j)
        if (actual[j] != expected[j]) {
            std::cerr << "Rank mismatch at " << arguments[j] << ": " << actual[j]
                      << " vs " << expected[j] << '\n';
            return 1;
        }
    std::cout << "primesieve " << primesieve::primesieve_version() << ", "
              << arguments.size() << " ranks checked, " << primes.size() + cumulative
              << " primes through " << queries.back().stop << '\n';
    return 0;
}
