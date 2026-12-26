// Verify isolation among square-free sets of size at least 112.
// Run with boards.txt on stdin. Each line contains fourteen row masks.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
constexpr int N = 14, M = N * N, K = 8;
using Mask = std::uint32_t;
using Triple = std::array<int, 3>;

void require(bool test, const std::string& message) {
    if (!test) throw std::runtime_error(message);
}

struct Search {
    // At vertex x, slot j describes the other three vertices of a square.
    // covered[x][v] selects the slots containing vertex v.
    Triple other[M][32];
    int degree[M]{};
    Mask covered[M][M]{};
    bool initial[M]{}, present[M]{};
    int empty[M]{}, count = 0;
    std::uint64_t nodes = 0;

    Search() {
        int total = 0;
        for (int d = 1; d < N; ++d)
            for (int y = 0; y + d < N; ++y)
                for (int x = 0; x + d < N; ++x) {
                    const int a = y * N + x;
                    const int s[] = {a, a + d, a + d * N, a + d * N + d};
                    ++total;
                    for (int j = 0; j < 4; ++j) {
                        const int u = s[j], k = degree[u]++;
                        require(k < 32, "too many incident squares");
                        for (int i = 0; i < 3; ++i) {
                            const int v = s[(j + i + 1) % 4];
                            other[u][k][i] = v;
                            covered[u][v] |= Mask{1} << k;
                            require(std::popcount(covered[u][v]) <= 2, "pair bound");
                        }
                    }
                }
        require(total == 819, "square count");
    }

    Mask conflicts(int x) const {
        Mask mask = 0;
        for (int j = 0; j < degree[x]; ++j) {
            const auto [a, b, c] = other[x][j];
            mask |= Mask(present[a] & present[b] & present[c]) << j;
        }
        return mask;
    }

    // Only delete original points. Any final set retaining all insertions
    // must omit at least one original vertex from each outstanding square.
    void hit(int next, int added, int removed, int x, Mask mask) {
        if (mask == 0) {
            if (added >= removed)
                throw std::runtime_error("another board of size at least 112");
            if (added < K) extend(next, added, removed);
            return;
        }
        if (std::popcount(mask) > 2 * (K - removed)) return;
        for (int v : other[x][std::countr_zero(mask)]) {
            if (!initial[v]) continue;
            present[v] = false;
            hit(next, added, removed + 1, x, mask & ~covered[x][v]);
            present[v] = true;
        }
    }

    void extend(int next, int added, int removed) {
        ++nodes;
        for (int i = next; i < count; ++i) {
            const int x = empty[i];
            const Mask mask = conflicts(x);
            if (std::popcount(mask) > 2 * (K - removed)) continue;
            present[x] = true;
            hit(i + 1, added + 1, removed, x, mask);
            present[x] = false;
        }
    }

    void verify(const std::array<int, N>& rows) {
        count = nodes = 0;
        for (int v = 0; v < M; ++v) {
            initial[v] = present[v] = (rows[v / N] >> (v % N)) & 1;
            if (!initial[v]) empty[count++] = v;
        }
        require(M - count == 112, "wrong initial cardinality");
        for (int v = 0; v < M; ++v)
            require(!initial[v] || !conflicts(v), "initial square");
        extend(0, 0, 0);
        std::cout << "Isolated through " << K << " insertions, "
                  << nodes << " extension calls\n";
    }
};
}  // namespace

int main() try {
    Search test;
    for (int i = 0; i < 2; ++i) {
        std::array<int, N> rows;
        for (int& v : rows) {
            require(bool(std::cin >> v), "missing row");
            require(v >= 0 && v < (1 << N), "invalid row mask");
        }
        test.verify(rows);
    }
    std::string extra;
    require(!(std::cin >> extra), "unexpected input");
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
