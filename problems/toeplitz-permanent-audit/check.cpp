#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <string_view>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

struct Result {
    std::uint64_t permanent;
    unsigned row_rank;
};

static std::vector<int> unrank(std::vector<int> remaining, unsigned rank,
                               const std::vector<unsigned>& factorial) {
    std::vector<int> row;
    row.reserve(remaining.size());
    while (!remaining.empty()) {
        const unsigned block = factorial[remaining.size() - 1];
        const auto digit = rank / block;
        row.push_back(remaining[digit]);
        remaining.erase(remaining.begin() + digit);
        rank %= block;
    }
    return row;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: check SIZE integers|primes\n";
        return 2;
    }
    const std::string_view size = argv[1];
    if (size != "9" && size != "10" && size != "11") return 2;
    const unsigned n = std::stoul(argv[1]);
    const std::string_view mode = argv[2];
    if (mode != "integers" && mode != "primes") return 2;
    const int primes[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31};
    std::vector<int> first_row(n);
    if (mode == "primes") {
        std::copy_n(primes, n, first_row.begin());
    } else {
        std::iota(first_row.begin(), first_row.end(), 1);
    }
    std::vector<unsigned> factorial(n + 1, 1);
    for (unsigned k = 2; k <= n; ++k) factorial[k] = k * factorial[k - 1];
    const unsigned full = (1u << n) - 1;
    const unsigned count = factorial[n];
    std::vector<Result> results(count);
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        unsigned worker = 0;
        unsigned workers = 1;
#ifdef _OPENMP
        worker = omp_get_thread_num();
        workers = omp_get_num_threads();
#endif
        const unsigned start = std::uint64_t(count) * worker / workers;
        const unsigned end = std::uint64_t(count) * (worker + 1) / workers;
        auto entries = unrank(first_row, start, factorial);
        std::vector<std::uint64_t> values(full + 1);
        for (unsigned rank = start; rank < end; ++rank) {
            values[0] = 1;
            for (unsigned mask = 1; mask <= full; ++mask) {
                const int row = std::popcount(mask) - 1;
                std::uint64_t total = 0;
                for (unsigned columns = mask; columns; columns &= columns - 1) {
                    const int column = std::countr_zero(columns);
                    total += values[mask ^ (1u << column)] * entries[std::abs(row - column)];
                }
                values[mask] = total;
            }
            results[rank] = {values[full], rank};
            std::next_permutation(entries.begin(), entries.end());
        }
    }

    std::sort(results.begin(), results.end(), [](const Result& a, const Result& b) {
        return a.permanent < b.permanent;
    });
    std::size_t collisions = 0;
    for (std::size_t i = 1; i < results.size(); ++i) {
        if (results[i - 1].permanent == results[i].permanent) {
            ++collisions;
            std::cout << "Equal residue " << results[i].permanent << " at zero-based row ranks "
                      << results[i - 1].row_rank << " and " << results[i].row_rank << '\n';
        }
    }
    std::cout << n << " " << mode << ": " << results.size() - collisions
              << "/" << results.size() << " distinct modulo 2^64\n";
}
