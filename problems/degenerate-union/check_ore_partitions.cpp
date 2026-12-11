#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Parts = std::array<unsigned, 16>;
struct Audit {
    Parts neighbors{};
    std::unordered_map<unsigned, std::unordered_set<uint64_t>> failed;
    std::vector<std::pair<unsigned, unsigned>> forest;
    unsigned long long examined = 0;

    // Remove vertices in a degeneracy order. Keep at most two edges to
    // later vertices in the 2-degenerate part and put the rest in the tree.
    // The part has 28 edges, one below the 29-edge maximum for this order.
    bool search(unsigned vertices, unsigned deficit, const Parts& components) {
        if (std::popcount(vertices) == 1) return deficit == 0;
        // Only relationships among vertices still available to join forest
        // components affect later cycle and connectivity checks.
        uint64_t key = 0;
        Parts canonical{};
        for (unsigned left = vertices; left; left &= left - 1) {
            unsigned v = std::countr_zero(left);
            auto& label = canonical[components[v]];
            if (!label) label = v + 1;
            key = (key << 4) | (label - 1);
        }
        unsigned bucket = vertices * 2 + deficit;
        if (auto it = failed.find(bucket); it != failed.end() && it->second.contains(key)) return false;
        ++examined;
        unsigned required = std::popcount(vertices) > 2 ? 2 : 1;
        for (unsigned left = vertices; left; left &= left - 1) {
            unsigned v = std::countr_zero(left);
            unsigned rest = vertices ^ (1U << v);
            unsigned adjacent = neighbors[v] & rest;
            auto try_keep = [&](unsigned keep, unsigned used) {
                Parts next = components;
                unsigned size = forest.size();
                for (unsigned pending = adjacent ^ keep; pending; pending &= pending - 1) {
                    unsigned x = std::countr_zero(pending);
                    unsigned from = next[x], to = next[v];
                    if (from == to) { forest.resize(size); return false; }
                    for (auto& component : next) if (component == from) component = to;
                    forest.emplace_back(v, x);
                }
                bool alive = false;
                for (unsigned roots = rest; roots; roots &= roots - 1)
                    if (next[std::countr_zero(roots)] == next[v]) { alive = true; break; }
                if (alive && search(rest, deficit - used, next)) return true;
                forest.resize(size);
                return false;
            };
            if (required == 1 && deficit && try_keep(0, 1)) return true;
            for (unsigned choices = adjacent; choices; choices &= choices - 1) {
                unsigned first = choices & -choices;
                if (required == 1 || deficit) {
                    if (try_keep(first, required - 1)) return true;
                }
                if (required == 2)
                    for (unsigned after = choices ^ first; after; after &= after - 1)
                        if (try_keep(first | (after & -after), 0)) return true;
            }
        }
        failed[bucket].insert(key);
        return false;
    }
};

int main() {
    unsigned count;
    if (std::scanf("%u", &count) != 1) return 1;
    unsigned long long examined = 0;
    for (unsigned i = 0; i < count; ++i) {
        Audit audit;
        for (unsigned e = 0; e < 43; ++e) {
            unsigned x, y;
            if (std::scanf("%u%u", &x, &y) != 2) return 1;
            audit.neighbors[x] |= 1U << y;
            audit.neighbors[y] |= 1U << x;
        }
        Parts root{};
        for (unsigned v = 0; v < 16; ++v) root[v] = v;
        bool possible = audit.search(65535, 1, root);
        examined += audit.examined;
        if (possible) {
            std::printf("partition in graph %u, %llu states\n", i, audit.examined);
            for (auto [x, y] : audit.forest) std::printf("%u-%u ", x, y);
            std::puts("");
            return 0;
        }
        if (i % 25 == 24) { std::printf("excluded %u of %u, %llu states\n", i+1, count, examined); std::fflush(stdout); }
    }
    std::printf("excluded all %u graphs, %llu states\n", count, examined);
}
