// Detect cubic commutator products via four-color relabeling orbits.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <charconv>
#include <iostream>
#include <numeric>
#include <string_view>
#include <vector>

#ifdef __BMI2__
#include <immintrin.h>
#endif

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

std::uint64_t extract_bits(std::uint64_t packed, std::uint64_t mask) {
#ifdef __BMI2__
    return _pext_u64(packed, mask);
#else
    std::uint64_t result = 0;
    for (std::uint64_t output = 1; mask; output <<= 1) {
        auto bit = mask & (~mask + 1);
        if (packed & bit) result |= output;
        mask ^= bit;
    }
    return result;
#endif
}

struct Shuffle {
    std::array<std::uint64_t, 3> masks;
    int second_shift;
    int third_shift;

    std::uint64_t apply(std::uint64_t packed) const {
        return (extract_bits(packed, masks[0]) << second_shift) |
               (extract_bits(packed, masks[1]) << third_shift) |
                extract_bits(packed, masks[2]);
    }
};

unsigned run_links(std::uint64_t packed, int width) {
    unsigned links = 0;
    for (int first = 0; first < width;) {
        const auto color = (packed >> (2 * first)) & 3;
        int end = first + 1;
        while (end < width && ((packed >> (2 * end)) & 3) == color) ++end;
        while (first < end) {
            int length = std::bit_floor(static_cast<unsigned>(end - first));
            links |= ((1u << (length - 1)) - 1) << first;
            first += length;
        }
    }
    return links;
}

std::vector<Shuffle> polarization_shuffles(int width, unsigned links) {
    struct Chunk {
        std::uint64_t mask;
        int size;
    };
    std::vector<Chunk> chunks;
    int assignment_count = 1;
    for (int first = 0; first < width;) {
        int length = 1 + std::countr_one(links >> first);
        chunks.push_back({((1ull << (2 * length)) - 1) << (2 * first), length});
        assignment_count *= 3;
        first += length;
    }

    std::vector<Shuffle> shuffles;
    for (int code = 0; code < assignment_count; ++code) {
        std::array<std::uint64_t, 3> masks{};
        std::array<int, 3> sizes{};
        int remaining = code;
        for (auto chunk : chunks) {
            int group = remaining % 3;
            remaining /= 3;
            masks[group] |= chunk.mask;
            sizes[group] += chunk.size;
        }
        if (*std::min_element(sizes.begin(), sizes.end()) != 0) {
            shuffles.push_back({masks, 2 * (sizes[1] + sizes[2]), 2 * sizes[2]});
        }
    }
    return shuffles;
}

}  // namespace

int main(int argc, char** argv) {
    const bool load_contexts = argc >= 2 && std::string_view(argv[1]) == "--arity-five-quotient";
    const bool verify_dual = argc == 4 && load_contexts && std::string_view(argv[2]) == "--verify-dual";
    const bool check_top = argc == 3 && load_contexts &&
                           std::string_view(argv[2]) == "--check-top-factorization";
    const bool screen_products = argc == 3 && load_contexts &&
                                 std::string_view(argv[2]) == "--screen-products";
    if (argc != 1 && !(argc == 2 && load_contexts) && !verify_dual && !check_top && !screen_products) {
        std::cerr << "Usage: " << argv[0]
                  << " [--arity-five-quotient [--verify-dual MASK | --check-top-factorization | --screen-products]]\n";
        return 2;
    }
    std::uint64_t dual_mask = 0;
    if (verify_dual) {
        std::string_view value = argv[3];
        auto parsed = std::from_chars(value.begin(), value.end(), dual_mask);
        if (parsed.ec != std::errc{} || parsed.ptr != value.end() || dual_mask == 0) {
            std::cerr << "Expected a nonzero unsigned decimal dual mask.\n";
            return 2;
        }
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
    auto toggle = [&](Row& row, int encoded_word) {
        int column = columns[encoded_word];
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
    int imported_dimension = 0;
    if (load_contexts) {
        std::array<int, colors> counts{};
        for (auto& count : counts) std::cin >> count;
        int dimension = 0;
        if (!(std::cin >> dimension) || counts != multiplicities || dimension < 0 ||
            dimension > 64 * projection_blocks || dimension > static_cast<int>(words.size())) {
            std::cerr << "Invalid arity-five quotient header.\n";
            return 2;
        }
        imported_dimension = dimension;
        if (check_top && (degree <= 5 || dimension == 0 || dimension > 64)) {
            std::cerr << "The top check needs degree above five and 1 to 64 imported coordinates.\n";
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
        if (verify_dual) {
            if (blocks != 1 || (dimension < 64 && dual_mask >> dimension)) {
                std::cerr << "Dual mask does not fit the imported coordinates.\n";
                return 2;
            }
            for (auto& coordinate : projection) {
                coordinate[0] = std::popcount(coordinate[0] & dual_mask) % 2;
            }
            pivots = std::vector<Pivot>(1);
            rank = words.size() - 1;
            std::cout << "Verifying dual mask on " << dimension << " imported coordinates.\n";
        } else {
            pivots = std::vector<Pivot>(dimension);
            rank = words.size() - dimension;
            std::cout << "Through arity five: dimension " << dimension << std::endl;
        }
        first_width = screen_products ? degree + 1 : 6;
    }

    std::vector<std::uint64_t> top_images;
    for (int width = first_width; width <= degree; ++width) {
        const bool record_top = check_top && width == degree;
        if (record_top) {
            if (words.size() - rank != static_cast<std::size_t>(imported_dimension)) {
                std::cerr << "Intermediate arities changed the imported quotient.\n";
                return 1;
            }
            top_images.resize(words.size());
        }
        // A degree-seven calculation checks both one-letter contexts of arity six.
        if (width != 6 || degree < 7) {
            std::vector<std::vector<Shuffle>> shuffle_cache(1u << (width - 1));
            std::vector<bool> cached(shuffle_cache.size());
            std::vector<Shuffle> temporary;
            std::size_t cache_size = 0;
            constexpr std::size_t cache_budget = 256 * 1024 * 1024 / sizeof(Shuffle);
            const auto local_mask = (1ull << (2 * width)) - 1;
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
                    const int shift = 2 * (degree - start - width);
                    const auto packed = static_cast<std::uint64_t>(encode(word));
                    const auto local = (packed >> shift) & local_mask;
                    const auto context = packed & ~(local_mask << shift);
                    const auto links = run_links(local, width);
                    if (!cached[links]) {
                        temporary = polarization_shuffles(width, links);
                        if (temporary.size() <= cache_budget - cache_size) {
                            cache_size += temporary.size();
                            shuffle_cache[links] = std::move(temporary);
                            cached[links] = true;
                        }
                    }
                    const auto& shuffles = cached[links] ? shuffle_cache[links] : temporary;
                    for (const auto& shuffle : shuffles) {
                        toggle(row, context | (shuffle.apply(local) << shift));
                    }
                    if (record_top) {
                        // At the top arity there is no exterior context. Rotations and reversals
                        // have the same image because intermediate arities left the quotient fixed.
                        for (int direction : {1, -1}) {
                            for (int offset = 0; offset < degree; ++offset) {
                                Word rotated;
                                for (int i = 0; i < degree; ++i) {
                                    rotated[i] = word[(offset + direction * i + degree) % degree];
                                }
                                top_images[columns[encode(rotated)]] = row[0];
                            }
                        }
                    }
                    if (verify_dual && row[0] != 0) {
                        std::cerr << "Dual mask failed a relation at arity " << width << ".\n";
                        return 1;
                    }
                    reduce(row, true);
                }
            }
        }
        int dimension = words.size() - rank;
        if (verify_dual) {
            std::cout << "Dual annihilates relations through arity " << width << std::endl;
        } else {
            std::cout << "Through arity " << width << ": dimension " << dimension << std::endl;
        }
        if (projection.empty() && dimension <= 64 * projection_blocks && width < degree) {
            project_columns(dimension);
        }
    }

    if (check_top) {
        std::array<std::uint64_t, 64> basis_images{};
        std::uint64_t covered = 0;
        for (std::size_t i = 0; i < words.size(); ++i) {
            auto coordinate = projection[i][0];
            if (std::has_single_bit(coordinate) && !(covered & coordinate)) {
                basis_images[std::countr_zero(coordinate)] = top_images[i];
                covered |= coordinate;
            }
        }
        if (std::popcount(covered) != imported_dimension) {
            std::cerr << "The imported coordinates do not contain the free basis.\n";
            return 2;
        }
        int discrepancies = 0;
        for (std::size_t i = 0; i < words.size(); ++i) {
            std::uint64_t expected = 0;
            auto bits = projection[i][0];
            while (bits) {
                expected ^= basis_images[std::countr_zero(bits)];
                bits &= bits - 1;
            }
            discrepancies += expected != top_images[i];
        }
        std::cout << "Top factorization discrepancies: " << discrepancies
                  << " of " << words.size() << '\n';
        return discrepancies == 0 ? 0 : 1;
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
            toggle(target, encode(term));
        }
        if (reduce(target, false)) {
            if (survivors == 0) {
                std::cout << "First surviving pairs:";
                for (auto pair : pairs) {
                    std::cout << ' ' << pair[0] << pair[1];
                }
                std::cout << '\n';
                if (load_contexts && !verify_dual && blocks == 1) {
                    // Start at the surviving free coordinate, then satisfy each pivot equation.
                    std::uint64_t dual = 1ull << (std::bit_width(target[0]) - 1);
                    for (int column = 0; column < static_cast<int>(pivots.size()); ++column) {
                        const auto& pivot = pivots[column];
                        if (!pivot.words.empty() && std::popcount(pivot.words[0] & dual) % 2) {
                            dual |= 1ull << column;
                        }
                    }
                    std::cout << "Dual mask: " << dual << '\n';
                }
            }
            ++survivors;
        }
    }
    std::cout << "Surviving orders: " << survivors << " of " << matched << '\n';
    if (verify_dual) return survivors > 0 ? 0 : 1;
    if (screen_products) return 0;
    if constexpr (multiplicities == std::array{3, 3, 2, 2}) {
        return words.size() - rank == 61 && matched == 310 && survivors == 300 ? 0 : 1;
    }
    return 0;
}
