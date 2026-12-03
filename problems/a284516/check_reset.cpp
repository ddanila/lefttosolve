// Exhaust the reachable digit contexts and rule out live states without a reset.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <set>
#include <string_view>
#include <unordered_map>
#include <vector>

using State = std::uint64_t;
constexpr int count = 10;
// Each digit's age occupies four bits. The pending flags start at bit 40.
constexpr int shift_mask = 4 * count;
// After a long run of zeros the zero of age 1 already has a partner.
constexpr State zero_context = 1;

struct Edges {
    State aged = 0;
    unsigned allowed = (1u << count) - 1;
    unsigned recent = 0;
};

Edges edges(State state) {
    Edges result;
    unsigned pending = state >> shift_mask;
    for (int digit = 0; digit < count; ++digit) {
        const unsigned bit = 1u << digit;
        const unsigned age = (state >> (4 * digit)) & 15;
        if (!age) continue;
        result.recent |= bit;
        if (age == unsigned(digit + 1)) {
            if (pending & bit) result.allowed &= bit;
        } else {
            result.allowed &= ~bit;
            result.aged |= State(age + 1) << (4 * digit);
            if (pending & bit) result.aged |= State(bit) << shift_mask;
        }
    }
    return result;
}

State append(Edges edge, int digit) {
    const unsigned bit = 1u << digit;
    State next = edge.aged | (State(1) << (4 * digit));
    if (!(edge.recent & bit)) next |= State(bit) << shift_mask;
    return next;
}

std::size_t diagram(std::vector<State> values) {
    std::sort(values.begin(), values.end());
    std::unordered_map<State, unsigned> unique;
    auto build = [&](auto&& recurse, auto first, auto last, int bit) -> unsigned {
        if (first == last) return 0;
        if (bit < 0) return 1;
        auto mid = std::partition_point(first, last, [&](State s) {
            return (s & (State(1) << bit)) == 0;
        });
        unsigned lo = recurse(recurse, first, mid, bit - 1);
        unsigned hi = recurse(recurse, mid, last, bit - 1);
        if (lo == hi) return lo;
        State key = (State(bit) << 58) | (State(lo) << 29) | State(hi);
        return unique.emplace(key, unique.size() + 2).first->second;
    };
    build(build, values.begin(), values.end(), 49);
    return unique.size();
}

State grouped(State state, bool flip) {
    State out = 0;
    for (int digit = 0; digit < count; ++digit) {
        State age = (state >> (4 * digit)) & 15;
        State pending = (state >> (shift_mask + digit)) & 1;
        int field = flip ? count - 1 - digit : digit;
        out |= (age | (pending << 4)) << (5 * field);
    }
    return out;
}

#include "check_symbolic.hpp"

struct RankDiagram {
    using Id = Diagram::Id;
    using Row = Diagram::Row;
    using Entry = std::pair<State, Id>;
    struct Node { int digit; Row row; };

    enum class Mode { exact, skip, merge };
    Id terminals;
    Mode mode;
    bool smallest_first;
    std::array<std::map<Row, Id>, count> unique;
    std::array<std::unordered_map<State, std::vector<Id>>, count> by_child;
    std::vector<Node> nodes;

    RankDiagram(Id terminals, Mode mode, bool smallest_first = false)
        : terminals(terminals), mode(mode), smallest_first(smallest_first) {}

    int ordered_digit(int position) const {
        return smallest_first ? count - 1 - position : position;
    }

    static State child_key(int field, Id child) {
        return (State(field) << 32) | child;
    }

    Id merge_row(int digit, const Row &row) {
        auto &index = by_child[digit];
        const std::vector<Id> *candidates = nullptr;
        for (int field = 0; field <= 2 * (digit + 1); ++field) {
            if (!row[field]) continue;
            const auto found = index.find(child_key(field, row[field]));
            if (found != index.end() &&
                (!candidates || found->second.size() < candidates->size()))
                candidates = &found->second;
        }
        if (!candidates) return 0;
        // A match is optional. Bound the work on rows with long posting lists.
        const auto limit = std::min<std::size_t>(candidates->size(), 128);
        for (std::size_t i = 0; i < limit; ++i) {
            const Id id = (*candidates)[i];
            auto &known = nodes[id - terminals - 1].row;
            bool compatible = true;
            for (int field = 0; field <= 2 * (digit + 1); ++field)
                if (known[field] && row[field] && known[field] != row[field]) {
                    compatible = false;
                    break;
                }
            if (!compatible) continue;
            for (int field = 0; field <= 2 * (digit + 1); ++field)
                if (!known[field] && row[field]) {
                    known[field] = row[field];
                    index[child_key(field, row[field])].push_back(id);
                }
            return id;
        }
        return 0;
    }

    Id build(int position, std::vector<Entry>::const_iterator first,
             std::vector<Entry>::const_iterator last) {
        if (first == last) return 0;
        if (position < 0) return first->second;
        const auto digit = ordered_digit(position);
        Row row{};
        const int fields = 2 * (digit + 1) + 1;
        for (int x = 0; x < fields && first != last; ++x) {
            auto mid = std::partition_point(first, last, [&](const Entry &entry) {
                return int((entry.first >> (5 * position)) & 31) <= x;
            });
            row[x] = build(position - 1, first, mid);
            first = mid;
        }
        Id common = 0;
        if (mode != Mode::exact) {
            // Ranks are used only inside the separately verified domain.
            for (int x = 0; x < fields; ++x) {
                if (!row[x]) continue;
                if (common && common != row[x]) {
                    common = 0;
                    break;
                }
                common = row[x];
            }
            if (common) return common;
        }
        auto [it, fresh] = unique[digit].emplace(row, 0);
        if (!fresh) return it->second;
        if (mode == Mode::merge) it->second = merge_row(digit, row);
        if (!it->second) {
            it->second = terminals + 1 + nodes.size();
            nodes.push_back({digit, row});
            if (mode == Mode::merge)
                for (int field = 0; field < fields; ++field)
                    if (row[field]) by_child[digit][child_key(field, row[field])].push_back(it->second);
        }
        return it->second;
    }

    template<class Emit> void sparse_tokens(Emit emit) const {
        for (const auto &node : nodes) {
            Id mask = 0;
            for (int field = 0; field <= 2 * (node.digit + 1); ++field)
                if (node.row[field]) mask |= Id(1) << field;
            emit((mask << 4) | node.digit);
            for (int field = 0; field <= 2 * (node.digit + 1); ++field)
                if (node.row[field]) emit(node.row[field]);
        }
    }

    std::size_t sparse_bytes() const {
        std::size_t bytes = 0;
        sparse_tokens([&](Id value) {
            do {
                ++bytes;
                value >>= 7;
            } while (value);
        });
        return bytes;
    }

    Id evaluate(Id root, State fields) const {
        while (root > terminals) {
            const auto &node = nodes[root - terminals - 1];
            root = node.row[(fields >> (5 * ordered_digit(node.digit))) & 31];
        }
        return root;
    }
};

std::vector<unsigned> encode_reset_words(const std::vector<State> &steps,
                                         const std::vector<bool> &selected,
                                         std::vector<std::uint32_t> &leaves) {
    auto keep = selected;
    std::vector<std::array<std::uint32_t, count>> children(steps.size());
    for (std::size_t id = steps.size(); --id > 0;) {
        if (!keep[id]) continue;
        const auto parent = steps[id] >> 4;
        const auto digit = steps[id] & 15;
        keep[parent] = true;
        children[parent][digit] = id;
    }

    std::vector<unsigned> tokens;
    if (selected[0]) leaves.push_back(0);
    unsigned previous_depth = 0;
    auto visit = [&](auto &&recurse, std::uint32_t parent, unsigned depth) -> void {
        for (unsigned digit = 0; digit < count; ++digit) {
            const auto child = children[parent][digit];
            if (!child) continue;
            const auto popped = previous_depth + 1 - depth;
            tokens.push_back(20 * popped + 2 * digit + unsigned(selected[child]));
            if (selected[child]) leaves.push_back(child);
            previous_depth = depth;
            recurse(recurse, child, depth + 1);
        }
    };
    visit(visit, 0, 1);
    return tokens;
}

void write_varint(std::ostream &out, unsigned token) {
    while (token >= 128) {
        out.put(char((token & 127) | 128));
        token >>= 7;
    }
    out.put(char(token));
}

bool write_reset_policy(const char *path, const RankDiagram &policy, RankDiagram::Id root) {
    std::ofstream out(path, std::ios::binary);
    write_varint(out, policy.terminals);
    write_varint(out, root);
    write_varint(out, policy.nodes.size());
    policy.sparse_tokens([&](auto token) { write_varint(out, token); });
    out.close();
    return bool(out);
}

bool write_reset_words(const char *path, bool keep_empty, const std::vector<unsigned> &tokens) {
    std::ofstream out(path, std::ios::binary);
    out.put(char(keep_empty));
    for (auto token : tokens) write_varint(out, token);
    out.close();
    return bool(out);
}

bool write_reset_merges(const char *path, const std::vector<std::array<unsigned, 3>> &merges) {
    std::ofstream out(path, std::ios::binary);
    for (const auto &step : merges)
        for (auto value : step) write_varint(out, value);
    out.close();
    return bool(out);
}

enum class PolicyMeasure { none, original, ascending, overrides, forced_overrides, bounded_overrides };

unsigned default_policy_digit(const Edges &edge) {
    const auto active = edge.allowed & edge.recent;
    return std::countr_zero(active ? active : edge.allowed);
}

unsigned overdue_policy_digit(State state) {
    const auto fields = diagram_fields(state);
    for (int digit = count - 1; digit >= 0; --digit) {
        if (((fields >> (5 * digit)) & 31) == unsigned(2 * (digit + 1)))
            return digit;
    }
    return count;
}

bool improve_policy(const std::vector<State> &states,
                    const std::unordered_map<State, std::uint32_t> &index,
                    const std::vector<std::uint32_t> &rank,
                    const std::vector<std::uint32_t> &returning,
                    std::vector<unsigned> &selected) {
    std::vector<std::uint32_t> parent(states.size());
    std::vector<std::vector<std::uint32_t>> children(states.size());
    std::vector<unsigned> distance(states.size()), height(states.size());
    for (auto source : returning) {
        if (source == 0) continue;
        const auto edge = edges(states[source]);
        const auto preferred = default_policy_digit(edge);
        const auto next = index.at(append(edge, preferred));
        if ((next == 0 || rank[next] != 0) && rank[next] + 1 == rank[source])
            selected[source] = preferred;
        parent[source] = index.at(append(edge, selected[source]));
        distance[source] = distance[parent[source]] + 1;
        children[parent[source]].push_back(source);
    }
    for (auto i = returning.rbegin(); i != returning.rend(); ++i)
        if (*i != 0) height[parent[*i]] = std::max(height[parent[*i]], height[*i] + 1);

    auto update_heights = [&](std::uint32_t source) {
        for (;;) {
            unsigned best = 0;
            for (auto child : children[source]) best = std::max(best, height[child] + 1);
            height[source] = best;
            if (source == 0) break;
            source = parent[source];
        }
    };

    std::size_t changes = 0;
    std::vector<std::uint32_t> pending;
    for (auto source : returning) {
        if (source == 0) continue;
        const auto edge = edges(states[source]);
        const auto digit = default_policy_digit(edge);
        if (digit == selected[source]) continue;
        const auto next = index.at(append(edge, digit));
        // All descendants of this state must still reset within 25 moves.
        if ((next != 0 && distance[next] == 0) || distance[next] + 1 + height[source] > 25)
            continue;
        auto ancestor = next;
        while (ancestor != 0 && ancestor != source) ancestor = parent[ancestor];
        if (ancestor == source) continue;

        const auto old = parent[source];
        auto &siblings = children[old];
        const auto entry = std::find(siblings.begin(), siblings.end(), source);
        if (entry == siblings.end()) return false;
        *entry = siblings.back();
        siblings.pop_back();
        parent[source] = next;
        selected[source] = digit;
        children[next].push_back(source);
        update_heights(old);
        update_heights(next);
        pending.push_back(source);
        while (!pending.empty()) {
            const auto child = pending.back();
            pending.pop_back();
            distance[child] = distance[parent[child]] + 1;
            pending.insert(pending.end(), children[child].begin(), children[child].end());
        }
        ++changes;
    }
    std::printf("default rewires within the 25-move bound: %zu\n", changes);
    return true;
}

bool measure_reset_words(const std::vector<State> &states,
                         const std::unordered_map<State, std::uint32_t> &index,
                         const std::vector<std::uint32_t> &rank,
                         const std::vector<std::uint32_t> &returning, const char *path,
                         const char *merge_path, const char *cover_path,
                         PolicyMeasure policy_measure, const char *policy_path) {
    // A word is identified by its first digit and the already interned suffix.
    // The reverse search lists resettable states in increasing distance order.
    std::vector<std::uint32_t> word(states.size());
    std::unordered_map<State, std::uint32_t> suffixes;
    using Box = std::array<unsigned, count>;
    std::vector<Box> boxes(1);
    std::vector<State> steps{0};
    boxes[0].fill(1);
    boxes[0][0] = 2;
    for (auto source : returning) {
        if (source == 0) continue;
        const auto edge = edges(states[source]);
        for (int digit = 0; digit < count; ++digit) {
            if (!(edge.allowed & (1u << digit))) continue;
            const auto dest = index.at(append(edge, digit));
            if (rank[dest] + 1 != rank[source] || (dest != 0 && word[dest] == 0)) continue;
            const State key = (State(word[dest]) << 4) | unsigned(digit);
            auto [entry, fresh] = suffixes.emplace(key, suffixes.size() + 1);
            word[source] = entry->second;
            if (fresh) {
                Box permitted{};
                const auto &tail = boxes[word[dest]];
                for (int layer = 0; layer < count; ++layer) {
                    for (int field = 0; field <= 2 * (layer + 1); ++field) {
                        const int image = field_image(layer, field, digit);
                        if (image >= 0 && (tail[layer] & (1u << image)))
                            permitted[layer] |= 1u << field;
                    }
                }
                boxes.push_back(permitted);
                steps.push_back(key);
            }
            break;
        }
    }
    const auto assigned = std::count_if(word.begin(), word.end(), [](auto id) { return id != 0; });
    std::printf("distinct lexicographic shortest reset words: %zu, covered contexts: %zu\n",
                suffixes.size() + 1, std::size_t(assigned) + 1);
    if (policy_measure != PolicyMeasure::none) {
        const bool bounded = policy_measure == PolicyMeasure::bounded_overrides;
        const bool skip_forced = policy_measure == PolicyMeasure::forced_overrides || bounded;
        const bool overrides = policy_measure == PolicyMeasure::overrides || skip_forced;
        const bool smallest_first = policy_measure != PolicyMeasure::original;
        std::vector<unsigned> selected;
        if (bounded) {
            selected.resize(states.size());
            for (auto source : returning) {
                if (source != 0 && word[source] == 0) return false;
                selected[source] = unsigned(steps[word[source]] & 15);
            }
            if (!improve_policy(states, index, rank, returning, selected)) return false;
        }
        auto ordered_fields = [smallest_first](State state) {
            const auto fields = diagram_fields(state);
            if (!smallest_first) return fields;
            State reversed = 0;
            for (int digit = 0; digit < count; ++digit)
                reversed = (reversed << 5) | ((fields >> (5 * digit)) & 31);
            return reversed;
        };
        for (bool include_rank : {false, true}) {
            if (smallest_first && include_rank) continue;
            std::vector<RankDiagram::Entry> labels;
            labels.reserve(returning.size());
            RankDiagram::Id largest = overrides ? 11 : 0;
            std::size_t exceptions = 0;
            std::size_t omitted = 0;
            for (auto source : returning) {
                if (source != 0 && word[source] == 0) return false;
                if (skip_forced && overdue_policy_digit(states[source]) < count) {
                    ++omitted;
                    continue;
                }
                auto label = source == 0 ? 1u :
                    2u + (include_rank ? 10u * rank[source] : 0u) + unsigned(steps[word[source]] & 15);
                if (bounded && source != 0) {
                    label = selected[source] == default_policy_digit(edges(states[source]))
                        ? 1 : 2 + selected[source];
                    exceptions += label != 1;
                } else if (overrides && source != 0) {
                    const auto edge = edges(states[source]);
                    const auto digit = default_policy_digit(edge);
                    if (digit >= count) return false;
                    const auto next = index.at(append(edge, digit));
                    if ((next == 0 || rank[next] != 0) && rank[next] + 1 == rank[source])
                        label = 1;
                    else
                        ++exceptions;
                }
                labels.emplace_back(ordered_fields(states[source]), label);
                largest = std::max(largest, label);
            }
            if (overrides) std::printf("reset policy overrides: %zu contexts\n", exceptions);
            if (skip_forced) std::printf("omitted forced states: %zu\n", omitted);
            std::sort(labels.begin(), labels.end());
            using Mode = RankDiagram::Mode;
            for (auto [mode, description] : {std::pair{Mode::exact, "exact"},
                                             std::pair{Mode::skip, "omit fixed subtrees"},
                                             std::pair{Mode::merge, "merge compatible rows"}}) {
                RankDiagram labeled(largest, mode, smallest_first);
                const auto root = labeled.build(count - 1, labels.begin(), labels.end());
                for (const auto &[fields, label] : labels) {
                    if (labeled.evaluate(root, fields) != label) {
                        std::fputs("labeled diagram does not reproduce the reset policy\n", stderr);
                        return false;
                    }
                }
                if (!include_rank && mode == Mode::merge) {
                    std::uint64_t moves = 0;
                    unsigned longest = 0;
                    for (auto source : returning) {
                        State state = states[source];
                        unsigned length = 0;
                        while (state != zero_context && length < 25) {
                            const auto edge = edges(state);
                            auto digit = skip_forced ? overdue_policy_digit(state) : count;
                            if (digit == count) {
                                const auto label = labeled.evaluate(root, ordered_fields(state));
                                if (label == 0 || label > 11 || (label == 1 && !overrides)) {
                                    std::fputs("reset policy did not choose a digit\n", stderr);
                                    return false;
                                }
                                digit = label == 1 ? default_policy_digit(edge) : label - 2;
                            }
                            if (digit >= count || !(edge.allowed & (1u << digit))) {
                                std::fputs("reset policy chose an illegal digit\n", stderr);
                                return false;
                            }
                            state = append(edge, digit);
                            ++length;
                        }
                        if (state != zero_context) {
                            std::fputs("reset policy exceeded 25 moves\n", stderr);
                            return false;
                        }
                        moves += length;
                        longest = std::max(longest, length);
                    }
                    std::printf("reset policy: %zu contexts, %llu moves, longest run %u\n",
                                returning.size(), static_cast<unsigned long long>(moves), longest);
                    if (policy_path && !write_reset_policy(policy_path, labeled, root)) {
                        std::fputs("could not write reset policy certificate\n", stderr);
                        return false;
                    }
                }
                std::printf("reset policy diagram (%s, %s): %zu nodes, %zu sparse bytes\n",
                            include_rank ? "digit and rank" : "digit only", description,
                            labeled.nodes.size(), labeled.sparse_bytes());
            }
        }
        return true;
    }
    const std::set<Box> unique(boxes.begin(), boxes.end());
    std::printf("distinct product sets of initial fields: %zu\n", unique.size());
    std::vector<std::pair<std::uint64_t, Box>> by_volume;
    for (const auto &box : unique) {
        std::uint64_t volume = 1;
        for (auto mask : box) volume *= std::popcount(mask);
        by_volume.emplace_back(volume, box);
    }
    std::sort(by_volume.rbegin(), by_volume.rend());
    std::vector<Box> maximal;
    for (const auto &[volume, box] : by_volume) {
        const auto covered = std::any_of(maximal.begin(), maximal.end(), [&](const Box &other) {
            for (int layer = count - 1; layer >= 0; --layer)
                if (box[layer] & ~other[layer]) return false;
            return true;
        });
        if (!covered) maximal.push_back(box);
    }
    std::printf("maximal product sets: %zu\n", maximal.size());
    const std::set<Box> retained(maximal.begin(), maximal.end());
    std::vector<bool> selected;
    selected.reserve(boxes.size());
    for (const auto &box : boxes) selected.push_back(retained.contains(box));
    std::vector<std::uint32_t> leaves;
    const auto tokens = encode_reset_words(steps, selected, leaves);
    std::size_t bytes = 0;
    for (auto token : tokens) bytes += 1 + (token >= 128);
    std::printf("shared suffix tree: %zu nonempty nodes, %zu varint bytes\n",
                tokens.size(), bytes);
    using Product = std::pair<Box, std::uint32_t>;
    std::vector<Product> merged;
    for (auto leaf : leaves) merged.emplace_back(boxes[leaf], merged.size());
    std::vector<std::array<unsigned, 3>> merges;
    auto next_id = static_cast<std::uint32_t>(merged.size());
    bool changed;
    do {
        changed = false;
        for (int layer = count - 1; layer >= 0; --layer) {
            std::map<Box, std::pair<unsigned, std::uint32_t>> groups;
            for (auto [box, id] : merged) {
                const auto mask = box[layer];
                box[layer] = 0;
                auto [entry, fresh] = groups.try_emplace(box, mask, id);
                if (fresh) continue;
                auto &[current, previous] = entry->second;
                if ((current | mask) == current) continue;
                if ((current | mask) == mask) {
                    current = mask;
                    previous = id;
                    continue;
                }
                merges.push_back({unsigned(layer), next_id - previous, next_id - id});
                current |= mask;
                previous = next_id++;
            }
            if (groups.size() == merged.size()) continue;
            changed = true;
            merged.clear();
            for (const auto &[key, value] : groups) {
                auto box = key;
                box[layer] = value.first;
                merged.emplace_back(box, value.second);
            }
        }
    } while (changed);
    std::size_t merge_bytes = 0;
    for (const auto &step : merges)
        for (auto value : step) {
            do {
                ++merge_bytes;
                value >>= 7;
            } while (value);
        }
    std::printf("products after merging one field at a time: %zu\n", merged.size());
    std::printf("merge steps: %zu, %zu varint bytes with backwards references\n",
                merges.size(), merge_bytes);
    Diagram products;
    auto domain = reachable_diagram(products, states);
    auto live = domain;
    Diagram::Id reset_union = 0;
    for (int step = 0; step < 10; ++step) {
        live = products.pre(domain, live);
        products.compact(domain, live, reset_union);
    }

    // Retain only the part of the word cover that is relevant to the domain.
    auto restrict_box = [&](auto &&recurse, int layer, Diagram::Id ref, const Box &box) -> Diagram::Id {
        if (layer < 0 || !ref) return ref;
        Diagram::Row row{};
        for (int field = 0; field <= 2 * (layer + 1); ++field)
            if (box[layer] & (1u << field))
                row[field] = recurse(recurse, layer - 1, products.child(layer, ref, field), box);
        return products.intern(layer, row);
    };
    for (std::size_t i = 0; i < merged.size(); ++i) {
        const auto covered = restrict_box(restrict_box, count - 1, domain, merged[i].first);
        reset_union = products.apply(reset_union, covered, Diagram::unite);
        if (i % 256 == 255) products.compact(domain, live, reset_union);
    }
    products.compact(domain, live, reset_union);
    const auto nodes = products.nodes();
    const bool included = products.apply(live, reset_union, Diagram::subtract) == 0;
    std::printf("product cover of the live set: %s (%zu retained diagram rows)\n",
                included ? "verified" : "failed", nodes);
    if (!included) return false;
    if (path && !write_reset_words(path, selected[0], tokens)) {
        std::fputs("could not write reset-word certificate\n", stderr);
        return false;
    }
    if (merge_path && !write_reset_merges(merge_path, merges)) {
        std::fputs("could not write reset merge certificate\n", stderr);
        return false;
    }
    if (cover_path) {
        std::ofstream out(cover_path, std::ios::binary);
        for (const auto &product : merged) write_varint(out, product.second);
        out.close();
        if (!out) {
            std::fputs("could not write reset cover indices\n", stderr);
            return false;
        }
    }
    return true;
}

bool has_deadline_collision(State state) {
    const unsigned pending = state >> shift_mask;
    unsigned deadlines = 0;
    for (int digit = 0; digit < count; ++digit) {
        if (!(pending & (1u << digit))) continue;
        const unsigned age = (state >> (4 * digit)) & 15;
        const unsigned due = digit + 1 - age;
        const unsigned bit = 1u << due;
        if (deadlines & bit) return true;
        deadlines |= bit;
    }
    return false;
}

std::uint32_t descent_score(State state) {
    const unsigned pending = state >> shift_mask;
    unsigned countPending = 0, debt = 0, residual = 0;
    for (int digit = 0; digit < count; ++digit) {
        const unsigned age = (state >> (4 * digit)) & 15;
        const bool owes = (pending & (1u << digit)) != 0;
        const unsigned waiting = age ? digit + 2 - age : 0;
        if (digit == 0) residual += owes ? 2 : age == 0 ? 1 : 0;
        else if (owes) {
            ++countPending;
            debt += waiting;
            residual += waiting + digit + 2;
        } else residual += waiting;
    }
    return (countPending << 16) | (debt << 8) | residual;
}

bool export_descent_overrides(const std::vector<State> &states,
    const std::unordered_map<State, std::uint32_t> &index,
    const std::vector<std::uint32_t> &offsets, const std::vector<std::uint32_t> &incoming,
    const std::vector<bool> &reset, const std::vector<std::uint32_t> &returning, const char *path) {
    constexpr unsigned fallback = 2;
    constexpr unsigned maxHops = 6;
    std::vector<std::uint32_t> score(states.size());
    for (auto context : returning) score[context] = descent_score(states[context]);

    std::vector<std::vector<std::uint32_t>> best{score};
    for (unsigned hops = 1; hops <= maxHops; ++hops) {
        auto layer = best.back();
        for (auto target : returning) {
            for (auto edge = offsets[target]; edge < offsets[target + 1]; ++edge) {
                const auto source = incoming[edge];
                layer[source] = std::min(layer[source], best.back()[target]);
            }
        }
        best.push_back(std::move(layer));
    }

    std::vector<RankDiagram::Entry> labels;
    std::set<unsigned> words;
    for (auto source : returning) {
        const auto bound = score[source];
        if (!source || best[fallback][source] < bound) continue;
        unsigned length = fallback + 1;
        while (length <= maxHops && best[length][source] >= bound) ++length;
        if (length > maxHops) return false;

        // A leading 1 encodes word length, including any leading zero digits.
        unsigned word = 1;
        auto current = source;
        for (unsigned left = length; left > 0; --left) {
            const auto edge = edges(states[current]);
            int digit = 0;
            for (; digit < count; ++digit) {
                if (!(edge.allowed & (1u << digit))) continue;
                const auto next = index.at(append(edge, digit));
                if (!reset[next] || best[left-1][next] >= bound) continue;
                word = 10 * word + digit;
                current = next;
                break;
            }
            if (digit == count) return false;
        }
        words.insert(word);
        const auto fields = diagram_fields(states[source]);
        State reversed = 0;
        for (int digit = 0; digit < count; ++digit)
            reversed = (reversed << 5) | ((fields >> (5 * digit)) & 31);
        labels.emplace_back(reversed, word);
    }

    const std::vector<unsigned> dictionary(words.begin(), words.end());
    for (auto &[fields, word] : labels)
        word = std::lower_bound(dictionary.begin(), dictionary.end(), word) - dictionary.begin() + 1;
    std::sort(labels.begin(), labels.end());
    RankDiagram diagram(dictionary.size(), RankDiagram::Mode::merge, true);
    const auto root = diagram.build(count - 1, labels.begin(), labels.end());
    for (auto [fields, label] : labels)
        if (diagram.evaluate(root, fields) != label) return false;

    std::ofstream out(path, std::ios::binary);
    write_varint(out, root);
    write_varint(out, dictionary.size());
    for (auto word : dictionary) write_varint(out, word);
    diagram.sparse_tokens([&](auto token) { write_varint(out, token); });
    out.close();
    if (!out) return false;
    std::printf("descent overrides: %zu contexts, %zu words, %zu rows\n",
                labels.size(), dictionary.size(), diagram.nodes.size());
    return true;
}

int main(int argc, char **argv) {
    const bool measure = argc == 2 && std::string_view(argv[1]) == "--measure-diagrams";
    const bool export_words = argc >= 3 && argc <= 5 &&
        std::string_view(argv[1]) == "--export-reset-words";
    const bool export_ascending = argc == 3 &&
        std::string_view(argv[1]) == "--export-reset-policy-ascending";
    const bool export_overrides = argc == 3 &&
        std::string_view(argv[1]) == "--export-reset-policy-overrides";
    const bool export_forced = argc == 3 &&
        std::string_view(argv[1]) == "--export-reset-policy-forced";
    const bool export_bounded = argc == 3 &&
        std::string_view(argv[1]) == "--export-reset-policy-bounded";
    const bool export_policy = export_bounded || export_forced || export_overrides || export_ascending ||
        (argc == 3 && std::string_view(argv[1]) == "--export-reset-policy");
    const bool measure_policy = export_policy ||
        (argc == 2 && std::string_view(argv[1]) == "--measure-reset-policy");
    auto policy_measure = PolicyMeasure::none;
    if (export_bounded) policy_measure = PolicyMeasure::bounded_overrides;
    else if (export_forced) policy_measure = PolicyMeasure::forced_overrides;
    else if (export_overrides) policy_measure = PolicyMeasure::overrides;
    else if (export_ascending) policy_measure = PolicyMeasure::ascending;
    else if (measure_policy) policy_measure = PolicyMeasure::original;
    const bool measure_words = export_words || measure_policy ||
        (argc == 2 && std::string_view(argv[1]) == "--measure-reset-words");
    const bool symbolic = argc == 2 && std::string_view(argv[1]) == "--symbolic";
    const bool exporting = argc == 3 && std::string_view(argv[1]) == "--export-certificate";
    const bool export_descent = argc == 3 && std::string_view(argv[1]) == "--export-descent-overrides";
    const bool export_exclusions = argc == 3 && std::string_view(argv[1]) == "--export-reset-exclusions";
    const bool replay = argc == 3 && std::string_view(argv[1]) == "--check-certificate";
    if (argc != 1 && !measure && !measure_words && !symbolic && !exporting && !export_exclusions && !export_descent && !replay) {
        std::fputs("usage: check_reset [--measure-diagrams | --measure-reset-words | --measure-reset-policy | --symbolic | "
                   "--export-reset-policy FILE | --export-reset-policy-ascending FILE | "
                   "--export-reset-policy-overrides FILE | --export-reset-policy-forced FILE | "
                   "--export-reset-policy-bounded FILE | --export-reset-exclusions FILE | "
                   "--export-descent-overrides FILE | "
                   "--export-reset-words FILE [MERGES [COVER]] | --export-certificate FILE | "
                   "--check-certificate FILE]\n", stderr);
        return 2;
    }
    if (replay) {
        Diagram diagram;
        Diagram::Id root;
        if (!read_certificate(argv[2], diagram, root)) {
            std::fputs("invalid certificate\n", stderr);
            return 2;
        }
        const bool passed = check_symbolic(diagram, root);
        std::puts(passed ? "symbolic bounded reset check passed" : "symbolic check failed");
        return passed ? 0 : 1;
    }
    constexpr std::size_t limit = 10000000;
    std::unordered_map<State, std::uint32_t> index;
    index.reserve(limit);
    std::vector<State> states{zero_context};
    index.emplace(zero_context, 0);
    for (std::size_t i = 0; i < states.size(); ++i) {
        auto edge = edges(states[i]);
        for (int digit = 0; digit < count; ++digit) {
            if (!(edge.allowed & (1u << digit))) continue;
            State next = append(edge, digit);
            if (index.emplace(next, states.size()).second) {
                states.push_back(next);
                if (states.size() == limit) {
                    std::printf("cap reached: %zu states, %zu expanded\n", states.size(), i);
                    return 2;
                }
            }
        }
    }
    if (symbolic || exporting) {
        Diagram diagram;
        const auto root = reachable_diagram(diagram, states);
        if (exporting && !write_certificate(argv[2], diagram, root)) {
            std::fputs("could not write certificate\n", stderr);
            return 2;
        }
        const bool passed = check_symbolic(diagram, root);
        std::puts(passed ? "symbolic bounded reset check passed" : "symbolic check failed");
        return passed ? 0 : 1;
    }
    std::vector<State> values;
    if (measure) {
        std::printf("packed diagram: %zu nodes\n", diagram(states));
        for (bool flip : {false, true}) {
            values.clear();
            for (auto s : states) values.push_back(grouped(s, flip));
            std::printf("grouped diagram, reverse=%d: %zu nodes\n", flip, diagram(values));
            std::fflush(stdout);
        }
    }
    const auto n = states.size();
    std::vector<std::uint32_t> offsets(n + 1);
    std::vector<std::uint8_t> degree(n);
    auto visit = [&](auto fn) {
        for (std::uint32_t i = 0; i < n; ++i) {
            auto edge = edges(states[i]);
            for (int digit = 0; digit < count; ++digit) {
                if (edge.allowed & (1u << digit))
                    fn(i, index.at(append(edge, digit)));
            }
        }
    };
    // Store predecessor lists in one contiguous array.
    visit([&](auto i, auto j) {
        ++offsets[j + 1];
        ++degree[i];
    });
    for (std::size_t j = 1; j <= n; ++j) offsets[j] += offsets[j - 1];
    std::vector<std::uint32_t> incoming(offsets.back());
    auto cursor = offsets;
    visit([&](auto i, auto j) { incoming[cursor[j]++] = i; });
    std::vector<bool> reset(n);
    std::vector<std::uint32_t> rank(n);
    std::vector<std::uint32_t> queue{0};
    reset[0] = true;
    for (std::size_t k = 0; k < queue.size(); ++k) {
        auto j = queue[k];
        for (auto e = offsets[j]; e < offsets[j + 1]; ++e) {
            auto i = incoming[e];
            if (!reset[i]) {
                reset[i] = true;
                rank[i] = rank[j] + 1;
                queue.push_back(i);
            }
        }
    }
    if (export_descent) {
        if (export_descent_overrides(states, index, offsets, incoming, reset, queue, argv[2])) return 0;
        std::fputs("could not write descent overrides\n", stderr);
        return 1;
    }
    if (export_exclusions) {
        std::vector<State> excluded;
        for (std::size_t i = 0; i < n; ++i)
            if (!reset[i] && !has_deadline_collision(states[i])) excluded.push_back(states[i]);
        Diagram diagram;
        const auto root = reachable_diagram(diagram, excluded);
        if (!write_certificate(argv[2], diagram, root)) {
            std::fputs("could not write reset exclusions\n", stderr);
            return 1;
        }
        std::printf("excluded contexts: %zu, rows: %zu\n", excluded.size(), diagram.nodes());
        return 0;
    }
    // The complement is closed under successors. Repeatedly remove its sinks.
    if (measure_words && !measure_reset_words(states, index, rank, queue,
                                              export_words ? argv[2] : nullptr,
                                              export_words && argc >= 4 ? argv[3] : nullptr,
                                              export_words && argc == 5 ? argv[4] : nullptr,
                                              policy_measure, export_policy ? argv[2] : nullptr)) return 1;
    const auto returning = queue.size();
    const auto longest_reset = *std::max_element(rank.begin(), rank.end());
    queue.clear();
    for (std::uint32_t i = 0; i < n; ++i)
        if (!reset[i] && degree[i] == 0) queue.push_back(i);
    for (std::size_t k = 0; k < queue.size(); ++k) {
        auto j = queue[k];
        for (auto e = offsets[j]; e < offsets[j + 1]; ++e) {
            auto i = incoming[e];
            if (!reset[i]) {
                rank[i] = std::max(rank[i], rank[j] + 1);
                if (--degree[i] == 0) queue.push_back(i);
            }
        }
    }
    const auto remaining = n - returning - queue.size();
    std::printf("states: %zu, edges: %zu, return: %zu, dead: %zu, nonreturning live: %zu\n",
                n, incoming.size(), returning, queue.size(), remaining);
    std::uint32_t longest_dead_path = 0;
    for (auto i : queue) longest_dead_path = std::max(longest_dead_path, rank[i]);
    std::printf("maximum shortest reset: %u digits, maximum dead path: %u digits\n",
                longest_reset, longest_dead_path);
    if (measure) {
        for (bool live : {true, false}) {
            values.clear();
            for (std::size_t i = 0; i < n; ++i)
                if (reset[i] == live) values.push_back(grouped(states[i], false));
            std::printf("grouped %s diagram: %zu nodes\n", live ? "returning" : "dead", diagram(values));
        }
    }
    if (measure && remaining == 0) {
        std::vector<State> bucket;
        auto add_bucket = [&](Diagram &ranked, auto includes) {
            bucket.clear();
            for (std::size_t i = 0; i < n; ++i)
                if (includes(i)) bucket.push_back(states[i]);
            reachable_diagram(ranked, bucket);
        };
        Diagram exact;
        for (bool winning : {true, false}) {
            const auto maximum = winning ? longest_reset : longest_dead_path;
            for (std::uint32_t r = 0; r <= maximum; ++r)
                add_bucket(exact, [&](auto i) { return reset[i] == winning && rank[i] == r; });
        }
        std::printf("shared exact-rank diagrams: %zu nodes\n", exact.nodes());

        Diagram binary;
        add_bucket(binary, [&](auto i) { return reset[i]; });
        for (std::uint32_t bit = 1; bit <= std::max(longest_reset, longest_dead_path); bit <<= 1)
            add_bucket(binary, [&](auto i) { return (rank[i] & bit) != 0; });
        std::printf("shared binary-rank diagrams: %zu nodes\n", binary.nodes());
        std::vector<RankDiagram::Entry> labels;
        labels.reserve(n);
        for (std::size_t i = 0; i < n; ++i) {
            const auto label = 1 + rank[i] + (reset[i] ? 0 : longest_reset + 1);
            labels.emplace_back(diagram_fields(states[i]), label);
        }
        std::sort(labels.begin(), labels.end());
        using Mode = RankDiagram::Mode;
        for (auto [mode, description] : {std::pair{Mode::exact, "exact"},
                                         std::pair{Mode::skip, "omit fixed subtrees"},
                                         std::pair{Mode::merge, "merge compatible rows"}}) {
            RankDiagram labeled(longest_reset + longest_dead_path + 2, mode);
            const auto root = labeled.build(count - 1, labels.begin(), labels.end());
            for (const auto &[fields, label] : labels) {
                if (labeled.evaluate(root, fields) != label) {
                    std::fputs("labeled diagram does not reproduce the ranks\n", stderr);
                    return 1;
                }
            }
            std::printf("labeled rank diagram (%s): %zu nodes, %zu sparse bytes\n",
                        description, labeled.nodes.size(), labeled.sparse_bytes());
        }
    }
    return remaining == 0 ? 0 : 1;
}
