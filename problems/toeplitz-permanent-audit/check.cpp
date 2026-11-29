#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string_view>
#include <vector>

struct Result {
    std::uint64_t permanent;
    unsigned row_rank;
};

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
    unsigned factorial = 1;
    for (unsigned k = 2; k <= n; ++k) factorial *= k;
    const unsigned full = (1u << n) - 1;
    std::vector<std::uint64_t> values(full + 1);
    std::vector<Result> results;
    results.reserve(factorial);
    do {
        values[0] = 1;
        for (unsigned mask = 1; mask <= full; ++mask) {
            const int row = std::popcount(mask) - 1;
            std::uint64_t total = 0;
            for (unsigned columns = mask; columns; columns &= columns - 1) {
                const int column = std::countr_zero(columns);
                total += values[mask ^ (1u << column)] * first_row[std::abs(row - column)];
            }
            values[mask] = total;
        }
        results.push_back({values[full], static_cast<unsigned>(results.size())});
    } while (std::next_permutation(first_row.begin(), first_row.end()));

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
