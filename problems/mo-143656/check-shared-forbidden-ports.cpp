// Exhaust the three coordinate partitions of eight distinct outside triples.
// Build with c++ -std=c++17 -O2 check-shared-forbidden-ports.cpp.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <string_view>
#include <vector>

constexpr int vertices = 8;
constexpr int label_degree = 4;
constexpr int subset_count = 1 << vertices;
using Labels = std::array<int, vertices>;
using PairMask = std::uint32_t;

struct Partition {
    Labels labels;
    Labels degrees;
    std::vector<int> sizes;
    std::array<int, subset_count> shared_ports{};
    PairMask equal_pairs = 0;
};

// Encode a partition in order of first appearance, removing label names.
int normalized_code(const Labels& labels) {
    Labels renaming;
    renaming.fill(-1);
    int next = 0;
    int code = 0;
    for (int label : labels) {
        if (renaming[label] < 0)
            renaming[label] = next++;
        code = code * vertices + renaming[label];
    }
    return code;
}

Partition profile(const Labels& labels, const Labels& counts) {
    Partition partition{};
    partition.labels = labels;
    for (int label = 0; label < vertices; ++label)
        partition.degrees[label] = label_degree - counts[label];
    for (int count : counts)
        if (count)
            partition.sizes.push_back(count);
    std::sort(partition.sizes.rbegin(), partition.sizes.rend());
    int pair = 0;
    for (int u = 0; u < vertices; ++u)
        for (int v = u + 1; v < vertices; ++v, ++pair)
            if (labels[u] == labels[v])
                partition.equal_pairs |= PairMask{1} << pair;
    for (int mask = 0; mask < subset_count; ++mask) {
        if (__builtin_popcount(mask) != 4)
            continue;
        Labels selected{};
        for (int v = 0; v < vertices; ++v)
            if (mask & (1 << v))
                ++selected[labels[v]];
        for (int label = 0; label < vertices; ++label)
            if (selected[label] == 2)
                partition.shared_ports[mask] += label_degree - counts[label];
    }
    return partition;
}

void enumerate_partitions(int vertex, int next, Labels& labels, Labels& counts,
                          std::vector<Partition>& partitions) {
    if (vertex == vertices) {
        partitions.push_back(profile(labels, counts));
        return;
    }
    for (int label = 0; label <= next; ++label) {
        if (counts[label] == label_degree)
            continue;
        labels[vertex] = label;
        ++counts[label];
        enumerate_partitions(vertex + 1, std::max(next, label + 1), labels, counts, partitions);
        --counts[label];
    }
}

Labels identity() {
    Labels permutation{};
    std::iota(permutation.begin(), permutation.end(), 0);
    return permutation;
}

std::vector<Labels> stabilizer_generators(const Partition& partition) {
    std::vector<std::vector<int>> blocks(partition.sizes.size());
    for (int v = 0; v < vertices; ++v)
        blocks[partition.labels[v]].push_back(v);
    std::vector<Labels> generators;
    for (const auto& block : blocks) {
        for (std::size_t k = 1; k < block.size(); ++k) {
            auto permutation = identity();
            std::swap(permutation[block.front()], permutation[block[k]]);
            generators.push_back(permutation);
        }
    }
    for (std::size_t i = 0; i < blocks.size(); ++i) {
        for (std::size_t j = i + 1; j < blocks.size(); ++j) {
            if (blocks[i].size() != blocks[j].size())
                continue;
            auto permutation = identity();
            for (std::size_t k = 0; k < blocks[i].size(); ++k)
                std::swap(permutation[blocks[i][k]], permutation[blocks[j][k]]);
            generators.push_back(permutation);
        }
    }
    return generators;
}

void mark_orbit(std::size_t start, const std::vector<Labels>& generators,
                const std::vector<Partition>& partitions,
                const std::map<int, std::size_t>& index, std::vector<bool>& seen) {
    std::queue<std::size_t> queue;
    queue.push(start);
    seen[start] = true;
    while (!queue.empty()) {
        auto current = queue.front();
        queue.pop();
        for (const auto& permutation : generators) {
            Labels relabeled{};
            for (int v = 0; v < vertices; ++v)
                relabeled[v] = partitions[current].labels[permutation[v]];
            auto image = index.at(normalized_code(relabeled));
            if (!seen[image]) {
                seen[image] = true;
                queue.push(image);
            }
        }
    }
}

int minimum_shared_ports(const Partition& a, const Partition& b, const Partition& c,
                         const std::vector<int>& pair_vertices, int maximum) {
    PairMask adjacent = a.equal_pairs | b.equal_pairs | c.equal_pairs;
    int best = maximum + 1;
    for (std::size_t i = 0; i < pair_vertices.size() && best; ++i) {
        if (adjacent & (PairMask{1} << i))
            continue;
        for (std::size_t j = i + 1; j < pair_vertices.size() && best; ++j) {
            if ((adjacent & (PairMask{1} << j)) || (pair_vertices[i] & pair_vertices[j]))
                continue;
            int mask = pair_vertices[i] | pair_vertices[j];
            best = std::min(best, a.shared_ports[mask] + b.shared_ports[mask] + c.shared_ports[mask]);
        }
    }
    return best;
}

// Align the port incidences of every selected label in degree-rank
// order to majorize the selected incidence counts over cores.
int worst_quarter_loss(const std::array<const Partition*, 3>& layers,
                       int pair, int exclude = 0) {
    std::array<int, label_degree - 1> ranks{};
    for (const auto* layer : layers) {
        unsigned names = 0;
        unsigned other = 0;
        for (int v = 0; v < vertices; ++v) {
            if (pair & (1 << v))
                names |= 1u << layer->labels[v];
            if (exclude & (1 << v))
                other |= 1u << layer->labels[v];
        }
        for (unsigned bits = names & ~other; bits; bits &= bits - 1) {
            int degree = layer->degrees[__builtin_ctz(bits)];
            for (int j = 0; j < degree; ++j)
                ++ranks[j];
        }
    }
    int result = 0;
    for (int rank : ranks)
        result += 3*std::max(0, rank - 2);
    return result;
}

bool quarter_bound(const Partition& a, const Partition& b, const Partition& c,
                   const std::vector<int>& pair_vertices) {
    const auto layers = std::array{&a, &b, &c};
    PairMask adjacent = a.equal_pairs | b.equal_pairs | c.equal_pairs;
    std::vector<int> possible;
    for (std::size_t i = 0; i < pair_vertices.size(); ++i)
        if (!(adjacent & (PairMask{1} << i)) && worst_quarter_loss(layers, pair_vertices[i]) <= 8)
            possible.push_back(pair_vertices[i]);
    for (std::size_t i = 0; i < possible.size(); ++i) {
        for (std::size_t j = i + 1; j < possible.size(); ++j) {
            int first = possible[i];
            int second = possible[j];
            if (first & second)
                continue;
            int chosen = first | second;
            int shared = a.shared_ports[chosen] + b.shared_ports[chosen] + c.shared_ports[chosen];
            if (4*shared + worst_quarter_loss(layers, first, second)
                    + worst_quarter_loss(layers, second, first) <= 16)
                return true;
        }
    }
    return false;
}

// A color can be blocked at one core if both of its labels in
// every layer still have ports. Each candidate color must avoid that.
bool could_use_fixed_pairs(const Partition& a, const Partition& b, const Partition& c,
                           const std::vector<int>& pair_vertices) {
    unsigned exhausted = 0;
    for (int v = 0; v < vertices; ++v)
        for (const auto* layer : {&a, &b, &c})
            if (!layer->degrees[layer->labels[v]])
                exhausted |= 1u << v;
    PairMask adjacent = a.equal_pairs | b.equal_pairs | c.equal_pairs;
    std::vector<int> possible;
    for (std::size_t i = 0; i < pair_vertices.size(); ++i) {
        int pair = pair_vertices[i];
        if (!(pair & exhausted) || (adjacent & (PairMask{1} << i)))
            continue;
        for (int previous : possible)
            if (!(pair & previous))
                return true;
        possible.push_back(pair);
    }
    return false;
}

int main(int argc, char** argv) {
    int print_cost = -1;
    if (argc == 2 && std::string_view(argv[1]) == "--tight")
        print_cost = 4;
    if (argc == 3 && std::string_view(argv[1]) == "--shared-cost") {
        std::string_view cost = argv[2];
        if (cost.size() == 1 && cost[0] >= '0' && cost[0] <= '4')
            print_cost = cost[0] - '0';
    }
    bool check_quarter = argc == 2 && std::string_view(argv[1]) == "--quarter-bound";
    bool check_fixed = argc == 2 && std::string_view(argv[1]) == "--fixed-choice-screen";
    if (argc != 1 && print_cost < 0 && !check_quarter && !check_fixed) {
        std::cerr << "usage: check-shared-forbidden-ports "
                     "[--tight | --quarter-bound | --fixed-choice-screen | --shared-cost N]\n";
        return 2;
    }
    Labels labels{}, counts{};
    std::vector<Partition> partitions;
    enumerate_partitions(0, 0, labels, counts, partitions);
    std::map<int, std::size_t> index;
    std::map<std::vector<int>, std::size_t> first;
    for (std::size_t i = 0; i < partitions.size(); ++i) {
        index.emplace(normalized_code(partitions[i].labels), i);
        first.emplace(partitions[i].sizes, i);
    }
    std::vector<int> pair_vertices;
    for (int u = 0; u < vertices; ++u)
        for (int v = u + 1; v < vertices; ++v)
            pair_vertices.push_back((1 << u) | (1 << v));

    constexpr int maximum = 4;
    std::array<unsigned long long, maximum + 1> histogram{}, quarter_certified{}, fixed_candidates{};
    // Permute layers to order their size signatures. Then permute vertices
    // to fix the first layer and quotient the second by its stabilizer.
    for (const auto& entry : first) {
        const auto& a = partitions[entry.second];
        auto generators = stabilizer_generators(a);
        std::vector<bool> seen(partitions.size());
        for (std::size_t j = 0; j < partitions.size(); ++j) {
            const auto& b = partitions[j];
            if (b.sizes < a.sizes || seen[j])
                continue;
            mark_orbit(j, generators, partitions, index, seen);
            for (const auto& c : partitions) {
                if (c.sizes < b.sizes || (a.equal_pairs & b.equal_pairs & c.equal_pairs))
                    continue;
                int best = minimum_shared_ports(a, b, c, pair_vertices, maximum);
                if (best > maximum) {
                    std::cerr << "No pair choice with at most " << maximum << " shared ports\n";
                    for (const auto* partition : {&a, &b, &c}) {
                        for (int label : partition->labels)
                            std::cerr << label;
                        std::cerr << '\n';
                    }
                    return 1;
                }
                ++histogram[best];
                if (check_quarter && quarter_bound(a, b, c, pair_vertices))
                    ++quarter_certified[best];
                if (check_fixed && could_use_fixed_pairs(a, b, c, pair_vertices))
                    ++fixed_candidates[best];
                if (best == print_cost) {
                    for (const auto* partition : {&a, &b, &c}) {
                        for (int label : partition->labels)
                            std::cout << label;
                        std::cout << ' ';
                    }
                    std::cout << '\n';
                }
            }
        }
    }
    if (print_cost >= 0)
        return 0;
    std::cout << partitions.size() << " partitions; "
              << std::accumulate(histogram.begin(), histogram.end(), 0ULL) << " configurations\n";
    if (check_quarter)
        std::cout << "shared cost, patterns, quarter-bound certificates\n";
    if (check_fixed)
        std::cout << "shared cost, patterns, patterns with eligible fixed pairs\n";
    for (int best = 0; best <= maximum; ++best) {
        std::cout << best << ' ' << histogram[best];
        if (check_quarter)
            std::cout << ' ' << quarter_certified[best];
        if (check_fixed)
            std::cout << ' ' << fixed_candidates[best];
        std::cout << '\n';
    }
}
