// Enumerate core profiles that fail every uniform quarter-bound choice.
// Input: one line of three coordinate rows per outside pattern.
// Output: the pattern, exceptional profile masks, and a TOTAL row.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
constexpr unsigned vertex_count = 8;
constexpr unsigned label_limit = 24;
constexpr unsigned loss_bits = 10;
constexpr unsigned loss_mask = (1u << loss_bits) - 1;
using Rows = std::array<std::string, 3>;

struct Candidate {
    Mask first, second, shared;
};

struct CoreType {
    Mask labels;
    std::vector<unsigned> losses;
};

struct SearchState {
    Mask remaining_low = 0, remaining_high = 0;
    std::size_t first_type = 0;
    std::vector<unsigned> losses;

    bool operator==(const SearchState& other) const {
        return remaining_low == other.remaining_low && remaining_high == other.remaining_high
            && first_type == other.first_type && losses == other.losses;
    }
};

struct SearchStateHash {
    std::size_t operator()(const SearchState& state) const {
        std::size_t hash = state.remaining_low;
        auto mix = [&](std::size_t value) {
            hash ^= value + 0x9e3779b9u + (hash << 6) + (hash >> 2);
        };
        mix(state.remaining_high);
        mix(state.first_type);
        for (unsigned loss : state.losses)
            mix(loss);
        return hash;
    }
};

int count(Mask mask) {
    return __builtin_popcount(mask);
}

int rank_bound(Mask labels, Mask one, Mask two, Mask three) {
    return 3*(std::max(0, count(labels & one) - 2)
              + std::max(0, count(labels & two) - 2)
              + std::max(0, count(labels & three) - 2));
}

bool within_budgets(unsigned loss, int left = 0, int right = 0, int total = 0) {
    return int(loss & loss_mask) + left <= 8
        && int((loss >> loss_bits) & loss_mask) + right <= 8
        && int(loss >> (2*loss_bits)) + total <= 16;
}

// Enumerate label maps induced by automorphisms of the outside triples.
using LabelNames = std::array<std::array<unsigned, vertex_count>, 3>;
using LabelMap = std::array<Mask, label_limit>;

std::vector<LabelMap> root_maps(const Rows& rows, const LabelNames& names, unsigned anchor) {
    std::array<unsigned, 3> layers{0, 1, 2};
    std::vector<LabelMap> result;
    do {
        std::array<unsigned, vertex_count> vertices{0, 1, 2, 3, 4, 5, 6, 7};
        do {
            LabelMap map{};
            bool consistent = true;
            for (unsigned d = 0; d < layers.size() && consistent; ++d) {
                unsigned target = layers[d];
                std::array<char, vertex_count> images{};
                unsigned seen = 0;
                for (unsigned v = 0; v < vertex_count; ++v) {
                    unsigned from = rows[d][v] - '0';
                    char to = rows[target][vertices[v]];
                    if (images[from]) {
                        if (images[from] != to) {
                            consistent = false;
                            break;
                        }
                        continue;
                    }
                    unsigned bit = 1u << (to - '0');
                    if (seen & bit) {
                        consistent = false;
                        break;
                    }
                    images[from] = to;
                    seen |= bit;
                    unsigned source_name = names[d][from];
                    unsigned target_name = names[target][to - '0'];
                    if (source_name < label_limit && target_name < label_limit)
                        map[source_name] = Mask{1} << target_name;
                }
            }
            if (consistent && map[anchor] == (Mask{1} << anchor))
                result.push_back(map);
        } while (std::next_permutation(vertices.begin(), vertices.end()));
    } while (std::next_permutation(layers.begin(), layers.end()));
    return result;
}

bool enumerate(const Rows& rows, unsigned shard, unsigned shards, unsigned second_shard, unsigned second_shards,
               bool memoize, bool symmetry, const std::unordered_set<Mask>& covered_roots) {
    LabelNames names{};
    std::array<std::vector<Mask>, 3> layers;
    unsigned next = 0;
    Mask low = 0, high = 0;
    for (unsigned d = 0; d < rows.size(); ++d) {
        layers[d] = {0};
        for (unsigned label = 0; label < vertex_count; ++label) {
            unsigned appearances = std::count(rows[d].begin(), rows[d].end(), '0' + label);
            if (appearances > 4)
                return false;
            if (!appearances || appearances == 4) {
                names[d][label] = label_limit;
                continue;
            }
            Mask bit = Mask{1} << next;
            names[d][label] = next++;
            unsigned degree = 4 - appearances;
            if (degree & 1)
                low |= bit;
            if (degree & 2)
                high |= bit;
            auto size = layers[d].size();
            for (std::size_t j = 0; j < size; ++j)
                if (count(layers[d][j]) < 2)
                    layers[d].push_back(layers[d][j] | bit);
        }
    }

    std::vector<std::pair<Mask, Mask>> independent;
    for (unsigned i = 0; i < vertex_count; ++i) {
        for (unsigned j = i + 1; j < vertex_count; ++j) {
            Mask labels = 0;
            unsigned equal = 0;
            for (unsigned d = 0; d < rows.size(); ++d) {
                equal += rows[d][i] == rows[d][j];
                for (unsigned v : {i, j}) {
                    unsigned k = names[d][rows[d][v] - '0'];
                    if (k < label_limit)
                        labels |= Mask{1} << k;
                }
            }
            if (equal == 3)
                return false;
            if (!equal)
                independent.push_back({(Mask{1} << i) | (Mask{1} << j), labels});
        }
    }
    std::vector<Candidate> candidates;
    for (std::size_t i = 0; i < independent.size(); ++i) {
        for (std::size_t j = i + 1; j < independent.size(); ++j) {
            auto [a, first] = independent[i];
            auto [b, second] = independent[j];
            if (a & b)
                continue;
            Mask shared = first & second;
            if (count(shared & low) + 2*count(shared & high) <= 4)
                candidates.push_back({first, second, shared});
        }
    }

    std::vector<CoreType> types;
    for (Mask a : layers[0]) {
        for (Mask b : layers[1]) {
            for (Mask c : layers[2]) {
                Mask marked = a | b | c;
                if (!marked)
                    continue;
                CoreType type{marked, {}};
                for (auto [first, second, shared] : candidates) {
                    int f = count(marked & first), g = count(marked & second);
                    int s = count(marked & shared), n = 6 - count(marked);
                    int l = std::max(0, 4*(f - 3) + n);
                    int r = std::max(0, 4*(g - 3) + n);
                    int t = 4*s + std::max(0, 4*(f - s - 3) + n) + std::max(0, 4*(g - s - 3) + n);
                    // At most 72 marked ports, so no sum can fill a 10-bit lane.
                    type.losses.push_back(l | (r << loss_bits) | (t << (2*loss_bits)));
                }
                types.push_back(type);
            }
        }
    }
    std::sort(types.begin(), types.end(), [](const auto& a, const auto& b) { return a.labels < b.labels; });
    std::array<std::vector<std::size_t>, label_limit> anchored;
    for (std::size_t i = 0; i < types.size(); ++i)
        for (Mask bits = types[i].labels; bits; bits &= bits - 1)
            anchored[__builtin_ctz(bits)].push_back(i);

    Mask first_anchor = (low | high) & -(low | high);
    for (Mask mask : covered_roots) {
        auto type = std::lower_bound(types.begin(), types.end(), mask,
                                     [](const CoreType& core, Mask labels) { return core.labels < labels; });
        if (!(mask & first_anchor) || type == types.end() || type->labels != mask)
            return false;
    }

    std::vector<bool> root_representative(types.size(), true);
    std::vector<LabelMap> symmetries;
    if (symmetry && (low | high)) {
        unsigned anchor = __builtin_ctz(low | high);
        symmetries = root_maps(rows, names, anchor);
        for (std::size_t i : anchored[anchor]) {
            Mask labels = types[i].labels;
            for (const auto& map : symmetries) {
                Mask image = 0;
                for (Mask bits = labels; bits; bits &= bits - 1)
                    image |= map[__builtin_ctz(bits)];
                if (image < labels) {
                    root_representative[i] = false;
                    break;
                }
            }
        }
    }

    std::uint64_t nodes = 0, bad = 0, pruned = 0;
    std::vector<unsigned> losses(candidates.size());
    std::vector<Mask> chosen;
    std::array<std::size_t, 73> last_good{};
    std::unordered_set<SearchState, SearchStateHash> certified;
    auto visit = [&](auto&& recurse, Mask remaining_low, Mask remaining_high,
                     unsigned previous_anchor, std::size_t previous_type) -> void {
        ++nodes;
        Mask one = remaining_low | remaining_high;
        Mask three = remaining_low & remaining_high;
        if (!one) {
            if (chosen.size() < 2 && second_shard != 0)
                return;
            for (unsigned loss : losses)
                if (within_budgets(loss))
                    return;
            ++bad;
            for (Mask profile : chosen)
                std::cout << profile << ' ';
            std::cout << '\n';
            return;
        }
        // If a candidate can tolerate the worst residual rank bounds,
        // it works for every completion of this prefix.
        auto closes = [&](std::size_t i) {
            auto [first, second, shared] = candidates[i];
            unsigned loss = losses[i];
            if (!within_budgets(loss))
                return false;
            int left = rank_bound(first, one, remaining_high, three);
            int right = rank_bound(second, one, remaining_high, three);
            if (!within_budgets(loss, left, right))
                return false;
            int total = 4*(count(shared & remaining_low) + 2*count(shared & remaining_high))
                + rank_bound(first & ~shared, one, remaining_high, three)
                + rank_bound(second & ~shared, one, remaining_high, three);
            return within_budgets(loss, left, right, total);
        };
        auto& preferred = last_good[chosen.size()];
        if (!candidates.empty() && closes(preferred)) {
            ++pruned;
            return;
        }
        for (std::size_t i = 0; i < candidates.size(); ++i) {
            if (i != preferred && closes(i)) {
                preferred = i;
                ++pruned;
                return;
            }
        }
        unsigned anchor = __builtin_ctz(one);
        // At depth one this shard may cover only some of the continuations.
        bool quotient_second = symmetry && chosen.size() == 1 && chosen.front() == first_anchor;
        bool cacheable = memoize && !chosen.empty() && !quotient_second
            && (second_shards == 1 || chosen.size() > 1);
        SearchState state;
        if (cacheable) {
            state = {remaining_low, remaining_high, anchor == previous_anchor ? previous_type : 0, losses};
            // Every loss component is nondecreasing. Candidates already over budget
            // are interchangeable with the same candidate at any other over-budget loss.
            for (auto& loss : state.losses)
                if (!within_budgets(loss))
                    loss = ~0u;
            if (certified.count(state)) {
                ++pruned;
                return;
            }
        }
        auto previous_bad = bad;
        unsigned position = 0;
        for (std::size_t i : anchored[anchor]) {
            if (chosen.empty() && (position++ % shards != shard || !root_representative[i]
                                   || covered_roots.count(types[i].labels)))
                continue;
            if (chosen.size() == 1 && position++ % second_shards != second_shard)
                continue;
            const auto& type = types[i];
            Mask marked = type.labels;
            if ((marked & one) != marked || (anchor == previous_anchor && i < previous_type))
                continue;
            // The singleton first core is the smallest possible root choice.
            // Maps fixing the current anchor preserve its branch and can
            // minimize the next core without changing the first choice.
            if (quotient_second) {
                bool minimum = true;
                for (const auto& map : symmetries) {
                    if (map[anchor] != (Mask{1} << anchor))
                        continue;
                    Mask image = 0;
                    for (Mask bits = marked; bits; bits &= bits - 1)
                        image |= map[__builtin_ctz(bits)];
                    if (image < marked) {
                        minimum = false;
                        break;
                    }
                }
                if (!minimum)
                    continue;
            }
            for (std::size_t j = 0; j < losses.size(); ++j)
                losses[j] += type.losses[j];
            chosen.push_back(marked);
            // Decrement exactly the selected labels in the two bit planes.
            recurse(recurse, remaining_low ^ marked, remaining_high ^ (marked & ~remaining_low),
                    anchor, i);
            chosen.pop_back();
            for (std::size_t j = 0; j < losses.size(); ++j)
                losses[j] -= type.losses[j];
        }
        // A subtree with exceptions may need to emit them again for a different prefix.
        // Cache only subtrees whose every completion passes the quarter bound.
        if (cacheable && bad == previous_bad) {
            if (certified.size() >= 500000)
                certified.clear();
            certified.insert(std::move(state));
        }
    };
    std::cout << rows[0] << ' ' << rows[1] << ' ' << rows[2] << '\n';
    visit(visit, low, high, label_limit, 0);
    std::cout << "TOTAL " << nodes << ' ' << bad << ' ' << pruned << '\n';
    return true;
}

int main(int argc, char** argv) {
    unsigned shard = 0, shards = 1, second_shard = 0, second_shards = 1;
    auto parse = [](std::string_view text, unsigned& result) {
        auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), result);
        return error == std::errc{} && end == text.data() + text.size();
    };
    std::unordered_set<Mask> covered_roots;
    while (argc > 2 && std::string_view(argv[argc-2]) == "--covered-root") {
        Mask mask;
        if (!parse(argv[argc-1], mask) || !covered_roots.insert(mask).second)
            return 2;
        argc -= 2;
    }
    bool symmetry = argc > 1 && std::string_view(argv[argc-1]) == "--symmetry";
    if (symmetry)
        --argc;
    bool memoize = argc > 1 && std::string_view(argv[argc-1]) == "--memo";
    if (memoize)
        --argc;
    if (argc >= 4 && std::string_view(argv[argc-3]) == "--second-shard") {
        if (!parse(argv[argc-2], second_shard) || !parse(argv[argc-1], second_shards)
            || second_shard >= second_shards)
            return 2;
        argc -= 3;
    }
    if (argc != 1 && (argc != 4 || std::string_view(argv[1]) != "--shard"
                     || !parse(argv[2], shard) || !parse(argv[3], shards) || shard >= shards)) {
        std::cerr << "usage: enumerate-quarter-obstructions [--shard INDEX COUNT] [--second-shard INDEX COUNT] [--memo] [--symmetry] [--covered-root MASK]...\n";
        return 2;
    }
    Rows rows;
    bool first_pattern = true;
    while (std::cin >> rows[0]) {
        if (!first_pattern && !covered_roots.empty())
            return 2;
        first_pattern = false;
        if (!(std::cin >> rows[1] >> rows[2]))
            return 2;
        for (const auto& row : rows)
            if (row.size() != vertex_count || row.find_first_not_of("01234567") != std::string::npos)
                return 2;
        if (!enumerate(rows, shard, shards, second_shard, second_shards, memoize, symmetry, covered_roots)) {
            std::cerr << "Invalid outside pattern\n";
            return 2;
        }
    }
}
