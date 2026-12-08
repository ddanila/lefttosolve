// Verify the degree-eight squarefree cubic quotient and four-commutator product.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

#ifdef CHECK_ARITY_SIX_CONTEXT
constexpr int degree = 7;
#else
constexpr int degree = 8;
#endif
using Word = std::array<int, degree>;
using Row = std::vector<std::uint64_t>;
std::array<int, degree + 1> factorial{1};

// Lexicographic rank of a permutation of the eight labels.
int position(const Word& word) {
    int index = 0;
    unsigned seen = 0;
    for (int i = 0; i < degree; ++i) {
        auto bit = 1u << word[i];
        index += (word[i] - std::popcount(seen & (bit - 1))) * factorial[degree - i - 1];
        seen |= bit;
    }
    return index;
}

void toggle(Row& row, const Word& word) {
    int index = position(word);
    row[index / 64] ^= 1ull << (index % 64);
}

int main() {
    for (int i = 1; i <= degree; ++i) factorial[i] = i * factorial[i - 1];
    const int blocks = (factorial[degree] + 63) / 64;
    std::vector<Row> pivots(factorial[degree]);
    int rank = 0;
    auto eliminate = [&](Row& row, bool insert) {
        for (int block = blocks - 1; block >= 0; --block) {
            while (row[block]) {
                int index = 64 * block + 63 - std::countl_zero(row[block]);
                auto& pivot = pivots[index];
                if (pivot.empty()) {
                    if (insert) {
                        pivot.assign(row.begin(), row.begin() + block + 1);
                        ++rank;
                    }
                    return true;
                }
                for (int j = 0; j <= block; ++j) row[j] ^= pivot[j];
            }
        }
        return false;
    };

#ifdef CHECK_ARITY_SIX_CONTEXT
    int rank_after_five = 0;
    bool redundant_six = false;
#endif
    // A row is a contextual polarization, using one representative per dihedral orbit.
    for (int length = 3; length <= degree; ++length) {
        std::vector<std::vector<int>> orders;
        std::vector<int> order(length);
        std::iota(order.begin(), order.end(), 0);
        do {
            int descents = 0;
            for (int i = 1; i < length; ++i) descents += order[i - 1] > order[i];
            if (descents == 2 || (descents == 1 && (length - 2) % 2) ||
                (descents == 0 && ((length - 1) * (length - 2) / 2) % 2)) {
                orders.push_back(order);
            }
        } while (std::next_permutation(order.begin(), order.end()));
        Word word;
        std::iota(word.begin(), word.end(), 0);
        do {
            for (int start = 0; start + length <= degree; ++start) {
                auto first = word.begin() + start;
                auto last = first + length;
                if (*first != *std::min_element(first, last) || first[1] > last[-1]) continue;
                Row row(blocks);
                Word term = word;
                for (const auto& p : orders) {
                    for (int i = 0; i < length; ++i) term[start + i] = word[start + p[i]];
                    toggle(row, term);
                }
                eliminate(row, true);
            }
        } while (std::next_permutation(word.begin(), word.end()));
        std::cout << "Through arity " << length << ": dimension " << factorial[degree] - rank << std::endl;
#ifdef CHECK_ARITY_SIX_CONTEXT
        if (length == 5) rank_after_five = rank;
        if (length == 6) {
            redundant_six = rank == rank_after_five;
            break;
        }
#endif
    }
#ifdef CHECK_ARITY_SIX_CONTEXT
    // At arity six the rank must match its value after arity five.
    return redundant_six ? 0 : 1;
#else
    Row target(blocks);
    for (int mask = 0; mask < (1 << (degree / 2)); ++mask) {
        Word word;
        std::iota(word.begin(), word.end(), 0);
        for (int i = 0; i < degree / 2; ++i)
            if (mask & (1 << i)) std::swap(word[2 * i], word[2 * i + 1]);
        toggle(target, word);
    }
    bool survives = eliminate(target, false);
    std::cout << "Product survives: " << survives << '\n';
    return factorial[degree] - rank == 492 && survives ? 0 : 1;
#endif
}
