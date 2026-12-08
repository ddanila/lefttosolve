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
#if defined(CUBIC_FOLDED_SEVEN) || defined(CUBIC_FOLDED_EIGHT)
constexpr bool folded = true;
constexpr int colors = 5;
constexpr int color_bits = 3;
#ifdef CUBIC_FOLDED_EIGHT
constexpr std::array<int, colors> multiplicities{8, 2, 2, 2, 2};
#else
constexpr std::array<int, colors> multiplicities{6, 2, 2, 2, 2};
#endif
#else
constexpr bool folded = false;
constexpr int colors = 4;
constexpr int color_bits = 2;
#ifndef CUBIC_COLOR_MULTIPLICITIES
#define CUBIC_COLOR_MULTIPLICITIES 3, 3, 2, 2
#endif
constexpr std::array<int, colors> multiplicities{CUBIC_COLOR_MULTIPLICITIES};
#endif
constexpr auto color_mask = (1ull << color_bits) - 1;
constexpr int degree = std::accumulate(multiplicities.begin(), multiplicities.end(), 0);
static_assert(degree >= 4 && degree % 2 == 0 && degree <= (folded ? 16 : 15));
static_assert(std::ranges::all_of(multiplicities, [](int n) { return n > 0; }));
using Word = std::array<int, degree>;
using Row = std::vector<std::uint64_t>;

std::uint64_t encode(const Word& word) {
    std::uint64_t code = 0;
    for (int color : word) {
        code = (code << color_bits) | color;
    }
    return code;
}

Word canonical_names(Word word) {
    if constexpr (folded) {
        std::array<int, colors> names{};
        int next = 1;
        for (int& color : word) {
            if (color != 0) {
                if (names[color] == 0) names[color] = next++;
                color = names[color];
            }
        }
    }
    return word;
}

bool is_dihedral_representative(const Word& labels, int start, int width) {
    for (int direction : {1, -1}) {
        for (int offset = 0; offset < width; ++offset) {
            if constexpr (folded) {
                Word rotated = labels;
                for (int i = 0; i < width; ++i) {
                    rotated[start + i] = labels[start + (offset + direction * i + width) % width];
                }
                if (canonical_names(rotated) < labels) return false;
                continue;
            }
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

#if defined(CUBIC_FOLDED_SEVEN) || defined(CUBIC_FOLDED_EIGHT)
// A folded word is determined by the eight minority positions and their
// matching into four anonymous pairs.
struct FoldedIndex {
    static constexpr int positions = degree == 14 ? 3003 : 12870;
    static constexpr int matchings = 105;
    std::array<int, 1 << degree> position_rank{};
    std::array<std::uint64_t, 1 << degree> minority_masks{};
    std::array<int, 1 << 16> matching_rank{};
    std::uint64_t lane_low = 0;

    FoldedIndex() {
        int position = 0;
        for (int i = 0; i < degree; ++i) lane_low |= 1ull << (3 * i);
        for (int mask = 0; mask < (1 << degree); ++mask) {
            if (std::popcount(static_cast<unsigned>(mask)) != 8) continue;
            position_rank[mask] = position++;
            for (int i = 0; i < degree; ++i) {
                if (mask & (1 << i)) minority_masks[mask] |= 3ull << (3 * i);
            }
        }
        std::array<int, 8> labels{0, 0, 1, 1, 2, 2, 3, 3};
        int next_rank = 0;
        do {
            std::array<int, 4> names{-1, -1, -1, -1};
            int next = 0, code = 0, canonical = 0;
            for (int label : labels) {
                if (names[label] < 0) names[label] = next++;
                code = 4 * code + label;
                canonical = 4 * canonical + names[label];
            }
            // The first appearance ordering is the lexicographically least relabeling.
            matching_rank[code] = code == canonical ? next_rank++ : matching_rank[canonical];
        } while (std::next_permutation(labels.begin(), labels.end()));
    }

    int operator()(std::uint64_t packed) const {
        const auto nonzero = (packed | (packed >> 1) | (packed >> 2)) & lane_low;
        const auto pos = extract_bits(nonzero, lane_low);
        const auto minor = extract_bits(packed - nonzero, minority_masks[pos]);
        return matchings * position_rank[pos] + matching_rank[minor];
    }
};

int word_key(std::uint64_t packed) {
    static const FoldedIndex index;
    return index(packed);
}

int column_slots(std::uint64_t) {
    return FoldedIndex::positions * FoldedIndex::matchings;
}
#else
int word_key(std::uint64_t packed) { return packed; }
int column_slots(std::uint64_t highest) { return highest + 1; }
#endif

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
        const auto color = (packed >> (color_bits * first)) & color_mask;
        int end = first + 1;
        while (end < width && ((packed >> (color_bits * end)) & color_mask) == color) ++end;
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
        chunks.push_back({((1ull << (color_bits * length)) - 1) << (color_bits * first), length});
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
            shuffles.push_back({masks, color_bits * (sizes[1] + sizes[2]), color_bits * sizes[2]});
        }
    }
    return shuffles;
}

}  // namespace

int main(int argc, char** argv) {
    const bool load_contexts = argc >= 2 && std::string_view(argv[1]) == "--arity-five-quotient";
    const bool verify_dual = (argc == 4 || (argc == 7 && std::string_view(argv[4]) == "--shard")) &&
                             load_contexts && std::string_view(argv[2]) == "--verify-dual";
    const bool check_top = argc == 3 && load_contexts &&
                           std::string_view(argv[2]) == "--check-top-factorization";
    const bool screen_products = argc == 3 && load_contexts &&
                                 std::string_view(argv[2]) == "--screen-products";
    if (argc != 1 && !(argc == 2 && load_contexts) && !verify_dual && !check_top && !screen_products) {
        std::cerr << "Usage: " << argv[0]
                  << " [--arity-five-quotient [--verify-dual MASK [--shard INDEX COUNT] | --check-top-factorization | --screen-products]]\n";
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
    std::size_t shard = 0;
    std::size_t shards = 1;
    if (verify_dual && argc == 7) {
        auto parse_size = [](std::string_view value, std::size_t& number) {
            auto parsed = std::from_chars(value.begin(), value.end(), number);
            return parsed.ec == std::errc{} && parsed.ptr == value.end();
        };
        if (!parse_size(argv[5], shard) || !parse_size(argv[6], shards) ||
            shards == 0 || shard >= shards) {
            std::cerr << "Shard index must be smaller than a positive shard count.\n";
            return 2;
        }
        std::cout << "Verifying relation shard " << shard << " of " << shards << ".\n";
    }
    if (folded && !load_contexts) {
        std::cerr << "The folded mode requires an imported folded arity-five quotient.\n";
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
    std::vector<int> columns(column_slots(encode(highest_code)), -1);
    do {
        if (canonical_names(labels) != labels) continue;
        int key = word_key(encode(labels));
        if (columns[key] >= 0) {
            std::cerr << "Duplicate color-orbit index.\n";
            return 2;
        }
        columns[key] = words.size();
        words.push_back(labels);
    } while (std::next_permutation(labels.begin(), labels.end()));
    if (folded && words.size() != columns.size()) {
        std::cerr << "The folded orbit index did not cover all columns.\n";
        return 2;
    }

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
    std::vector<std::uint8_t> dual_values;
    auto toggle = [&](Row& row, std::uint64_t encoded_word) {
        const int key = word_key(encoded_word);
        if (verify_dual) {
            row[0] ^= dual_values[key];
            return;
        }
        int column = columns[key];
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
        if (folded && dimension != 23) {
            std::cerr << "Expected 23 coordinates in the folded arity-five quotient.\n";
            return 2;
        }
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
        std::cin >> std::ws;
        if (std::cin.peek() != std::char_traits<char>::eof()) {
            std::cerr << "Unexpected trailing arity-five coordinates.\n";
            return 2;
        }
        if (verify_dual) {
            if (blocks != 1 || (dimension < 64 && dual_mask >> dimension)) {
                std::cerr << "Dual mask does not fit the imported coordinates.\n";
                return 2;
            }
            // The one-bit verifier can index the functional directly by word key.
            dual_values.resize(columns.size());
            for (std::size_t key = 0; key < columns.size(); ++key) {
                if (columns[key] >= 0) {
                    dual_values[key] = std::popcount(projection[columns[key]][0] & dual_mask) % 2;
                }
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
            const auto local_mask = (1ull << (color_bits * width)) - 1;
            for (std::size_t word_index = shard; word_index < words.size();) {
                const auto& word = words[word_index];
                // A stride larger than the remainder finishes this shard without overflow.
                word_index += std::min(shards, words.size() - word_index);
                for (int start = 0; start + width <= degree; ++start) {
                    // In higher degrees all arity-seven contexts are equal modulo arities at most five.
                    if (width == 7 && degree >= 8 && (start != 0 || word != words.front())) {
                        continue;
                    }
                    if (!is_dihedral_representative(word, start, width)) {
                        continue;
                    }
                    Row row(blocks);
                    const int shift = color_bits * (degree - start - width);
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
                                top_images[columns[word_key(encode(rotated))]] = row[0];
                            }
                        }
                    }
                    if (verify_dual && row[0] != 0) {
                        std::cerr << "Dual mask failed at arity " << width
                                  << ", start " << start << ", word ";
                        for (int color : word) std::cerr << color;
                        std::cerr << ".\n";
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
    int matched = 0;
    int survivors = 0;
    std::array<std::array<int, 2>, factors> pairs;
    auto visit_orders = [&](auto&& recurse, int depth, std::array<int, colors> remaining) -> void {
        if (depth < factors) {
            for (auto pair : pair_types) {
                auto [a, b] = pair;
                if (remaining[a] == 0 || remaining[b] == 0) continue;
                auto next = remaining;
                --next[a];
                --next[b];
                pairs[factors - 1 - depth] = pair;
                recurse(recurse, depth + 1, next);
            }
            return;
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
    };
    visit_orders(visit_orders, 0, multiplicities);
    std::cout << "Surviving orders: " << survivors << " of " << matched << '\n';
    if (verify_dual) return survivors > 0 ? 0 : 1;
    if (screen_products) return 0;
    if constexpr (std::ranges::equal(multiplicities, std::array{3, 3, 2, 2})) {
        return words.size() - rank == 61 && matched == 310 && survivors == 300 ? 0 : 1;
    }
    return 0;
}
