// Exhaust the reachable digit contexts and rule out live states without a reset.
#include <algorithm>
#include <cstdint>
#include <cstdio>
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

int main(int argc, char **argv) {
    const bool measure = argc == 2 && std::string_view(argv[1]) == "--measure-diagrams";
    const bool symbolic = argc == 2 && std::string_view(argv[1]) == "--symbolic";
    const bool exporting = argc == 3 && std::string_view(argv[1]) == "--export-certificate";
    const bool replay = argc == 3 && std::string_view(argv[1]) == "--check-certificate";
    if (argc != 1 && !measure && !symbolic && !exporting && !replay) {
        std::fputs("usage: check_reset [--measure-diagrams | --symbolic | "
                   "--export-certificate FILE | --check-certificate FILE]\n", stderr);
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
    // The complement is closed under successors. Repeatedly remove its sinks.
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
    }
    return remaining == 0 ? 0 : 1;
}
