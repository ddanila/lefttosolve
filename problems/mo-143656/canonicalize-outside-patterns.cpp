// Canonicalize an eight-vertex outside pattern under vertex, label,
// and coordinate renaming. Read one line of three coordinate rows per pattern.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <string>
#include <vector>

constexpr unsigned vertices = 8;
using Row = std::array<unsigned, vertices>;
using Key = std::array<std::uint32_t, 3>;

// Encode the coordinate labels in order of first appearance.
std::uint32_t encode(const Row& row, const Row& order) {
    Row names;
    names.fill(vertices);
    unsigned next = 0;
    std::uint32_t key = 0;
    for (unsigned i : order) {
        unsigned label = row[i];
        if (names[label] == vertices)
            names[label] = next++;
        key = (key << 3) | names[label];
    }
    return key;
}

std::vector<Row> grouped_orders(const Row& row) {
    std::vector<std::vector<unsigned>> blocks(vertices);
    for (unsigned i = 0; i < vertices; ++i)
        blocks[row[i]].push_back(i);
    blocks.erase(std::remove_if(blocks.begin(), blocks.end(),
                                [](const auto& block) { return block.empty(); }),
                 blocks.end());
    std::sort(blocks.begin(), blocks.end(),
              [](const auto& a, const auto& b) { return a.size() > b.size(); });
    std::vector<Row> orders;
    Row current{};
    auto visit = [&](auto&& recurse, unsigned position, unsigned offset, unsigned used) -> void {
        if (position == blocks.size()) {
            orders.push_back(current);
            return;
        }
        for (unsigned j = 0; j < blocks.size(); ++j) {
            if ((used & (1u << j)) || blocks[j].size() != blocks[position].size())
                continue;
            auto& block = blocks[j];
            do {
                std::copy(block.begin(), block.end(), current.begin() + offset);
                recurse(recurse, position + 1, offset + block.size(), used | (1u << j));
            } while (std::next_permutation(block.begin(), block.end()));
        }
    };
    visit(visit, 0, 0, 0);
    return orders;
}

unsigned symmetry_count(const Row& row) {
    Row counts{};
    std::array<unsigned, vertices + 1> blocks_by_size{};
    for (unsigned label : row)
        ++counts[label];
    unsigned result = 1;
    for (unsigned count : counts) {
        if (!count)
            continue;
        result *= ++blocks_by_size[count];
        for (unsigned factor = 2; factor <= count; ++factor)
            result *= factor;
    }
    return result;
}

Key canonical(const std::array<Row, 3>& rows, std::map<Row, std::vector<Row>>& cache) {
    std::array<unsigned, 3> scores = {
        symmetry_count(rows[0]), symmetry_count(rows[1]), symmetry_count(rows[2])
    };
    unsigned least = *std::min_element(scores.begin(), scores.end());
    Key best;
    best.fill(std::numeric_limits<std::uint32_t>::max());
    for (unsigned d = 0; d < rows.size(); ++d) {
        if (scores[d] != least)
            continue;
        auto found = cache.find(rows[d]);
        if (found == cache.end())
            found = cache.emplace(rows[d], grouped_orders(rows[d])).first;
        const auto& orders = found->second;
        auto first = encode(rows[d], orders.front());
        if (first > best.front())
            continue;
        for (const auto& order : orders) {
            auto second = encode(rows[(d + 1)%3], order);
            auto third = encode(rows[(d + 2)%3], order);
            Key candidate = {first, std::min(second, third), std::max(second, third)};
            best = std::min(best, candidate);
        }
    }
    return best;
}

int main() {
    std::array<std::string, 3> input;
    std::map<Row, std::vector<Row>> cache;
    while (std::cin >> input[0]) {
        if (!(std::cin >> input[1] >> input[2])) {
            std::cerr << "Incomplete outside pattern\n";
            return 2;
        }
        std::array<Row, 3> rows{};
        for (unsigned d = 0; d < rows.size(); ++d) {
            if (input[d].size() != vertices || input[d].find_first_not_of("01234567") != std::string::npos) {
                std::cerr << "Each coordinate must contain eight labels in 0..7\n";
                return 2;
            }
            for (unsigned i = 0; i < vertices; ++i)
                rows[d][i] = input[d][i] - '0';
        }
        auto key = canonical(rows, cache);
        for (unsigned d = 0; d < key.size(); ++d) {
            if (d)
                std::cout << ' ';
            for (int i = vertices - 1; i >= 0; --i)
                std::cout << ((key[d] >> (3*i)) & 7);
        }
        std::cout << '\n';
    }
}
