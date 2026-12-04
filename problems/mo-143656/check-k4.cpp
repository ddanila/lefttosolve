#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>

using Mask = std::uint16_t;
using Slice = std::array<int, 4>;
using Perm = std::array<int, 4>;

struct Entry {
    Mask mask;
    Slice cells;
    unsigned counts;
};

bool colorable(Mask remaining, const std::array<Mask, 16>& adjacent,
               std::array<Mask, 6>& colors, int used) {
    if (remaining == 0) return true;
    int vertex = -1;
    int best = -1;
    for (Mask active = remaining; active; active &= active - 1) {
        const int candidate = std::countr_zero(active);
        int saturation = 0;
        for (int c = 0; c < used; ++c) {
            saturation += (colors[c] & adjacent[candidate]) != 0;
        }
        if (saturation == 6) return false;
        int score = 16 * saturation + std::popcount(Mask(remaining & adjacent[candidate]));
        if (score > best) {
            best = score;
            vertex = candidate;
        }
    }
    const Mask bit = Mask(1u << vertex);
    remaining ^= bit;
    for (int c = 0; c < used; ++c) {
        if (colors[c] & adjacent[vertex]) continue;
        colors[c] |= bit;
        if (colorable(remaining, adjacent, colors, used)) return true;
        colors[c] ^= bit;
    }
    if (used < 6) {
        colors[used] = bit;
        if (colorable(remaining, adjacent, colors, used + 1)) return true;
        colors[used] = 0;
    }
    return false;
}

bool check(const std::array<Entry, 4>& slices) {
    std::array<Mask, 4> row{}, col{};
    for (int a = 0; a < 4; ++a) {
        for (int i = 0; i < 4; ++i) {
            const int cell = slices[a].cells[i];
            row[cell / 4] |= Mask(1u << (4 * a + i));
            col[cell % 4] |= Mask(1u << (4 * a + i));
        }
    }
    std::array<Mask, 16> adjacent{};
    for (int a = 0; a < 4; ++a) {
        for (int i = 0; i < 4; ++i) {
            const int cell = slices[a].cells[i], vertex = 4 * a + i;
            adjacent[vertex] = (Mask(15u << (4 * a)) | row[cell / 4] | col[cell % 4])
                ^ Mask(1u << vertex);
        }
    }
    std::array<Mask, 6> colors{};
    constexpr Mask allVertices = 65535;
    if (!colorable(allVertices, adjacent, colors, 0)) return false;

    // Check the returned coloring against the triples independently of search.
    Mask covered = 0;
    for (Mask members : colors) {
        if (covered & members) return false;
        covered |= members;
        for (Mask pending = members; pending; pending &= pending - 1) {
            const int v = std::countr_zero(pending);
            const int x = slices[v / 4].cells[v % 4];
            for (Mask others = pending & (pending - 1); others; others &= others - 1) {
                const int w = std::countr_zero(others);
                const int y = slices[w / 4].cells[w % 4];
                if (v / 4 == w / 4 || x / 4 == y / 4 || x % 4 == y % 4) return false;
            }
        }
    }
    return covered == allVertices;
}

int main() {
    // Radix 16 prevents carries between degree counts of any pair of slices.
    unsigned target = 0;
    for (int i = 0; i < 8; ++i) target |= 4u << (4 * i);
    std::vector<Entry> slices;
    std::vector<int> representatives;
    for (unsigned mask = 1; mask < 65536; ++mask) {
        if (std::popcount(mask) != 4) continue;
        Entry entry{Mask(mask), {}, 0};
        unsigned cells = mask;
        for (int& cell : entry.cells) {
            cell = std::countr_zero(cells);
            cells &= cells - 1;
            entry.counts += ((1u << (4 * (cell / 4))) + (1u << (4 * (4 + cell % 4))));
        }
        slices.push_back(entry);
        bool smallest = true;
        Perm rp{0, 1, 2, 3};
        do {
            Perm cp{0, 1, 2, 3};
            do {
                unsigned transformed = 0;
                for (int cell : entry.cells) transformed |= 1u << (4 * rp[cell / 4] + cp[cell % 4]);
                if (transformed < mask) smallest = false;
            } while (smallest && std::next_permutation(cp.begin(), cp.end()));
        } while (smallest && std::next_permutation(rp.begin(), rp.end()));
        if (smallest) representatives.push_back(int(slices.size()) - 1);
    }
    const int size = int(slices.size());
    std::unordered_map<unsigned, std::vector<std::pair<int, int>>> pairByCounts;
    for (int i = 0; i < size; ++i)
        for (int j = i; j < size; ++j)
            pairByCounts[unsigned(slices[i].counts) + unsigned(slices[j].counts)].emplace_back(i, j);
    std::uint64_t total = 0;
    for (int first : representatives) {
        std::uint64_t checked = 0;
        for (int second = 0; second < size; ++second) {
            unsigned sum = unsigned(slices[first].counts) + unsigned(slices[second].counts);
            bool valid = true;
            for (int digit = 0; digit < 8; ++digit) {
                if ((sum >> (4 * digit) & 15u) > 4) valid = false;
            }
            if (!valid) continue;
            const auto group = pairByCounts.find(unsigned(target) - sum);
            if (group == pairByCounts.end()) continue;
            for (auto [third, fourth] : group->second) {
                if (third < second) continue;
                if (!check({slices[first], slices[second], slices[third], slices[fourth]})) {
                    std::cout << "failed to find or verify a coloring for masks " << slices[first].mask << ' ' << slices[second].mask << ' '
                              << slices[third].mask << ' ' << slices[fourth].mask << '\n';
                    return 1;
                }
                ++checked;
            }
        }
        total += checked;
        std::cout << "representative " << slices[first].mask << ", checked " << checked << '\n';
    }
    std::cout << "all " << total << " cases across " << representatives.size() << " representatives passed\n";
}
