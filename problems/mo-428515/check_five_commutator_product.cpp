// Detect cubic commutator products via four-color relabeling orbits.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string_view>
#include <vector>

namespace {
constexpr int colors = 4;
#ifndef CUBIC_COLOR_MULTIPLICITIES
#define CUBIC_COLOR_MULTIPLICITIES 3, 3, 2, 2
#endif
constexpr std::array<int, colors> multiplicities{CUBIC_COLOR_MULTIPLICITIES};
constexpr int degree = std::accumulate(multiplicities.begin(), multiplicities.end(), 0);
static_assert(degree >= 4 && degree % 2 == 0 && degree <= 15);
static_assert(std::ranges::all_of(multiplicities, [](int n) { return n > 0; }));
using Word = std::array<int, degree>;
using Row = std::vector<std::uint64_t>;

int encode(const Word& word) {
    int code = 0;
    for (int color : word) {
        code = colors * code + color;
    }
    return code;
}

bool is_dihedral_representative(const Word& labels, int start, int width) {
    for (int direction : {1, -1}) {
        for (int offset = 0; offset < width; ++offset) {
            for (int i = 0; i < width; ++i) {
                int other = labels[start + (offset + direction * i + width) % width];
                if (other < labels[start + i]) {
                    return false;
                }
                if (other > labels[start + i]) {
                    break;
                }
            }
        }
    }
    return true;
}

std::vector<Word> polarization_orders(int width) {
    // Encode the concatenated increasing subsequences in four bits per index.
    constexpr int index_bits = 4;
    static_assert(degree * index_bits <= 64);
    std::vector<std::uint64_t> assignments;
    int assignment_count = 1;
    for (int i = 0; i < width; ++i) {
        assignment_count *= 3;
    }
    for (int code = 0; code < assignment_count; ++code) {
        std::array<std::uint64_t, 3> subsequences{};
        std::array<int, 3> sizes{};
        int remaining = code;
        for (int i = 0; i < width; ++i) {
            int group = remaining % 3;
            remaining /= 3;
            subsequences[group] = (subsequences[group] << index_bits) | i;
            ++sizes[group];
        }
        if (*std::min_element(sizes.begin(), sizes.end()) != 0) {
            std::uint64_t order = (subsequences[0] << (index_bits * sizes[1])) | subsequences[1];
            assignments.push_back((order << (index_bits * sizes[2])) | subsequences[2]);
        }
    }

    std::sort(assignments.begin(), assignments.end());
    std::vector<Word> orders;
    for (auto first = assignments.begin(); first != assignments.end();) {
        auto after = std::upper_bound(first, assignments.end(), *first);
        if ((after - first) % 2 != 0) {
            Word order{};
            auto packed = *first;
            for (int i = width - 1; i >= 0; --i) {
                order[i] = packed & ((1u << index_bits) - 1);
                packed >>= index_bits;
            }
            orders.push_back(order);
        }
        first = after;
    }
    return orders;
}
}  // namespace

int main(int argc, char** argv) {
    const bool load_contexts = argc == 2 && std::string_view(argv[1]) == "--arity-five-quotient";
    if (argc != 1 && !load_contexts) {
        std::cerr << "Usage: " << argv[0] << " [--arity-five-quotient]\n";
        return 2;
    }
    Word labels{};
    auto first = labels.begin();
    for (int color = 0; color < colors; ++color) {
        first = std::fill_n(first, multiplicities[color], color);
    }
    Word highest_code;
    highest_code.fill(colors - 1);
    std::vector<Word> words;
    std::vector<int> columns(encode(highest_code) + 1, -1);
    do {
        columns[encode(labels)] = words.size();
        words.push_back(labels);
    } while (std::next_permutation(labels.begin(), labels.end()));

    int blocks = (words.size() + 63) / 64;
    struct Pivot {
        int first_block = 0;
        Row words;
    };
    std::vector<Pivot> pivots(words.size());
    unsigned rank = 0;
    auto reduce = [&](Row& row, bool insert) {
        for (int block = blocks - 1; block >= 0; --block) {
            while (row[block]) {
                int index = 64 * block + 63 - std::countl_zero(row[block]);
                auto& pivot = pivots[index];
                if (pivot.words.empty()) {
                    if (insert) {
                        auto nonzero = std::find_if(row.begin(), row.begin() + block + 1,
                                                    [](std::uint64_t value) { return value != 0; });
                        pivot.first_block = nonzero - row.begin();
                        pivot.words.assign(nonzero, row.begin() + block + 1);
                        ++rank;
                    }
                    return true;
                }
                for (int j = pivot.first_block; j <= block; ++j) {
                    row[j] ^= pivot.words[j - pivot.first_block];
                }
            }
        }
        return false;
    };
    constexpr int projection_blocks = 8;
    std::vector<std::array<std::uint64_t, projection_blocks>> projection;
    auto toggle = [&](Row& row, const Word& term) {
        int column = columns[encode(term)];
        if (projection.empty()) {
            row[column / 64] ^= 1ull << (column % 64);
        } else {
            for (int j = 0; j < blocks; ++j) {
                row[j] ^= projection[column][j];
            }
        }
    };
    auto project_columns = [&](int dimension) {
        // A pivot is a relation between its last column and earlier columns.
        // Walk forward once to express every original column in the free basis.
        const int projected_blocks = (dimension + 63) / 64;
        projection.resize(words.size());
        int free_index = 0;
        for (int column = 0; column < static_cast<int>(words.size()); ++column) {
            const auto& pivot = pivots[column];
            auto& coordinate = projection[column];
            if (pivot.words.empty()) {
                coordinate[free_index / 64] = 1ull << (free_index % 64);
                ++free_index;
                continue;
            }
            for (int j = 0; j < static_cast<int>(pivot.words.size()); ++j) {
                auto bits = pivot.words[j];
                while (bits) {
                    int earlier = 64 * (pivot.first_block + j) + std::countr_zero(bits);
                    if (earlier < column) {
                        for (int block = 0; block < projected_blocks; ++block) {
                            coordinate[block] ^= projection[earlier][block];
                        }
                    }
                    bits &= bits - 1;
                }
            }
        }
        pivots = std::vector<Pivot>(dimension);
        blocks = projected_blocks;
    };

    int first_width = 3;
    if (load_contexts) {
        std::array<int, colors> counts{};
        for (auto& count : counts) std::cin >> count;
        int dimension = 0;
        if (!(std::cin >> dimension) || counts != multiplicities || dimension < 0 ||
            dimension > 64 * projection_blocks || dimension > static_cast<int>(words.size())) {
            std::cerr << "Invalid arity-five quotient header.\n";
            return 2;
        }
        projection.resize(words.size());
        blocks = (dimension + 63) / 64;
        for (auto& coordinate : projection) {
            for (int block = 0; block < blocks; ++block) {
                if (!(std::cin >> coordinate[block])) {
                    std::cerr << "Incomplete arity-five coordinates.\n";
                    return 2;
                }
            }
            if (dimension % 64 != 0 && coordinate[blocks - 1] >> (dimension % 64)) {
                std::cerr << "Arity-five coordinate exceeds the quotient dimension.\n";
                return 2;
            }
        }
        pivots = std::vector<Pivot>(dimension);
        rank = words.size() - dimension;
        first_width = 6;
        std::cout << "Through arity five: dimension " << dimension << std::endl;
    }

    for (int width = first_width; width <= degree; ++width) {
        // A degree-seven calculation checks both one-letter contexts of arity six.
        if (width != 6 || degree < 7) {
            const auto orders = polarization_orders(width);
            for (const auto& word : words) {
                for (int start = 0; start + width <= degree; ++start) {
                    // In higher degrees all arity-seven contexts are equal modulo arities at most five.
                    if (width == 7 && degree >= 8 && (start != 0 || word != words.front())) {
                        continue;
                    }
                    if (!is_dihedral_representative(word, start, width)) {
                        continue;
                    }
                    Row row(blocks);
                    Word term = word;
                    for (const auto& order : orders) {
                        for (int i = 0; i < width; ++i) {
                            term[start + i] = word[start + order[i]];
                        }
                        toggle(row, term);
                    }
                    reduce(row, true);
                }
            }
        }
        int dimension = words.size() - rank;
        std::cout << "Through arity " << width << ": dimension " << dimension << std::endl;
        if (projection.empty() && dimension <= 64 * projection_blocks && width < degree) {
            project_columns(dimension);
        }
    }

    std::vector<std::array<int, 2>> pair_types;
    for (int a = 0; a < colors; ++a) {
        for (int b = a + 1; b < colors; ++b) {
            pair_types.push_back({a, b});
        }
    }
    constexpr int factors = degree / 2;
    int order_count = 1;
    for (int i = 0; i < factors; ++i) {
        order_count *= pair_types.size();
    }
    int matched = 0;
    int survivors = 0;
    for (int code = 0; code < order_count; ++code) {
        int remaining = code;
        std::array<int, colors> counts{};
        std::array<std::array<int, 2>, factors> pairs;
        for (auto& pair : pairs) {
            pair = pair_types[remaining % pair_types.size()];
            remaining /= pair_types.size();
            ++counts[pair[0]];
            ++counts[pair[1]];
        }
        if (counts != multiplicities) {
            continue;
        }
        ++matched;
        Row target(blocks);
        for (int mask = 0; mask < (1 << factors); ++mask) {
            Word term;
            for (int i = 0; i < factors; ++i) {
                int swap = (mask >> i) & 1;
                term[2 * i] = pairs[i][swap];
                term[2 * i + 1] = pairs[i][1 - swap];
            }
            toggle(target, term);
        }
        if (reduce(target, false)) {
            if (survivors == 0) {
                std::cout << "First surviving pairs:";
                for (auto pair : pairs) {
                    std::cout << ' ' << pair[0] << pair[1];
                }
                std::cout << '\n';
            }
            ++survivors;
        }
    }
    std::cout << "Surviving orders: " << survivors << " of " << matched << '\n';
    if constexpr (multiplicities == std::array{3, 3, 2, 2}) {
        return words.size() - rank == 61 && matched == 310 && survivors == 300 ? 0 : 1;
    }
    return 0;
}
