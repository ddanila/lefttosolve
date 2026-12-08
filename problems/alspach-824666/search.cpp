#include <algorithm>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using Cycle = std::vector<int>;
using Decomposition = std::vector<Cycle>;

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    std::mt19937 rng(824666);
    const int iterations = std::stoi(argv[1]);
    int n, triangles, squares, pentagons, extra;
    while (std::cin >> n >> triangles >> squares >> pentagons >> extra) {
        Decomposition cycles(1, Cycle(n));
        cycles.insert(cycles.end(), triangles, Cycle(3));
        cycles.insert(cycles.end(), squares, Cycle(4));
        cycles.insert(cycles.end(), pentagons, Cycle(5));
        if (extra) cycles.emplace_back(extra);
        auto edge = [n](int a, int b) {
            if (a > b) std::swap(a, b);
            return a * n + b;
        };
        std::vector<int> permutation(n);
        std::iota(permutation.begin(), permutation.end(), 0);
        std::vector<int> counts(n * n);
        int score = 0;
        auto update = [&](const Cycle &cycle, int delta) {
            for (std::size_t i = 0; i < cycle.size(); ++i) {
                int &count = counts[edge(cycle[i], cycle[(i + 1) % cycle.size()])];
                score -= std::max(0, count - 1);
                count += delta;
                score += std::max(0, count - 1);
            }
        };
        for (int restart = 0; restart < 4; ++restart) {
            std::fill(counts.begin(), counts.end(), 0);
            score = 0;
            if (n % 2 == 0) {
                for (int a = 0; a < n; a += 2) counts[edge(a, a + 1)] = 1;
            }
            for (Cycle &cycle : cycles) {
                std::shuffle(permutation.begin(), permutation.end(), rng);
                std::copy_n(permutation.begin(), cycle.size(), cycle.begin());
                update(cycle, 1);
            }
            const int goal = (n - 1) / 2;
            std::vector<int> degree(n);
            for (const Cycle &cycle : cycles)
                for (int vertex : cycle) ++degree[vertex];
            for (int vertex = 0; vertex < n; ++vertex) {
                while (degree[vertex] > goal) {
                    int missing = 0;
                    while (degree[missing] >= goal) ++missing;
                    for (Cycle &cycle : cycles) {
                        auto position = std::find(cycle.begin(), cycle.end(), vertex);
                        if (position == cycle.end() || std::find(cycle.begin(), cycle.end(), missing) != cycle.end())
                            continue;
                        update(cycle, -1);
                        *position = missing;
                        update(cycle, 1);
                        --degree[vertex];
                        ++degree[missing];
                        break;
                    }
                }
            }
            for (int step = 0; step < iterations && score; ++step) {
                int first = rng() % cycles.size(), second = rng() % cycles.size();
                if (first == second) {
                    Cycle &cycle = cycles[first];
                    int i = rng() % cycle.size(), j = rng() % cycle.size();
                    if (i == j) continue;
                    int before = score;
                    update(cycle, -1);
                    std::swap(cycle[i], cycle[j]);
                    update(cycle, 1);
                    double temperature = 0.04 + 0.8 * (1.0 - double(step) / iterations);
                    if (score > before &&
                        std::generate_canonical<double, 32>(rng) >= std::exp((before - score) / temperature)) {
                        update(cycle, -1);
                        std::swap(cycle[i], cycle[j]);
                        update(cycle, 1);
                    }
                    continue;
                }
                Cycle &a = cycles[first], &b = cycles[second];
                int &u = a[rng() % a.size()], &v = b[rng() % b.size()];
                if (std::find(a.begin(), a.end(), v) != a.end() ||
                    std::find(b.begin(), b.end(), u) != b.end()) continue;
                int before = score;
                update(a, -1);
                update(b, -1);
                std::swap(u, v);
                update(a, 1);
                update(b, 1);
                double temp = 0.04 + 0.8 * (1.0 - double(step) / iterations);
                if (score > before &&
                    std::generate_canonical<double, 32>(rng) >= std::exp((before - score) / temp)) {
                    update(a, -1);
                    update(b, -1);
                    std::swap(u, v);
                    update(a, 1);
                    update(b, 1);
                }
            }
            if (score == 0) break;
        }
        std::cout << n << ' ' << triangles << ' ' << squares << ' ' << pentagons << ' ' << extra << ' ' << score;
        if (score == 0) {
            for (const Cycle &cycle : cycles) {
                std::cout << " ;";
                for (int vertex : cycle) std::cout << ' ' << vertex;
            }
        }
        std::cout << std::endl;
    }
}
