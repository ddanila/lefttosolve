// Count reflection-invariant square-free subsets of a 14 by 14 grid.
// Set SIDE to a smaller even number to check against brute force.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string_view>
#include <utility>
#include <vector>

#ifndef SIDE
#define SIDE 14
#endif
namespace {
using Mask = unsigned;
using Word = std::uint64_t;
constexpr int n = SIDE;
static_assert(n >= 2 && n <= 14 && n % 2 == 0);
constexpr int h = n / 2, space = 1 << n, words = (space + 63) / 64;
constexpr auto order = [] {
    std::array<int, h> o{};
    for (int i = 0; i < h; ++i) o[i] = i;
    if constexpr (n == 14) {
        o[4] = 6;
        o[5] = 4;
        o[6] = 5;
    }
    return o;
}();

bool clash(Mask rows, int d) { return rows & (rows >> d); }
Mask neighbors(Mask rows, int d) { return (rows >> d) | (rows << d); }

// A bit denotes one possible row mask. Larger masks by population come first.
struct Choices {
    Word bits[words]{};

    int first() const {
        for (int b = 0; b < words; ++b)
            if (bits[b]) return 64 * b + std::countr_zero(bits[b]);
        std::abort();  // Every branch retains the empty mask.
    }
};
struct Column {
    std::vector<Mask> option;
    int size[space]{};
    int end[n + 1]{};  // Exclusive upper bound on indices with population >= k.
    int blocks{};

    void build(int i, Choices& all) {
        for (Mask x = 0; x < space; ++x)
            if (!clash(x, n - 1 - 2 * i)) option.push_back(x);
        auto key = [](Mask x) { return std::pair{-std::popcount(x), x}; };
        std::sort(option.begin(), option.end(),
                  [&](Mask a, Mask b) { return key(a) < key(b); });
        blocks = (option.size() + 63) / 64;
        for (int k = 0; k < int(option.size()); ++k) {
            all.bits[k / 64] |= Word{1} << (k % 64);
            size[k] = std::popcount(option[k]);
            end[size[k]] = k + 1;
        }
    }
} cols[h];

// For each choice in i, a bitset of compatible choices in j. Choices that
// induce the same forbidden edges on rows share one bitset.
struct Compatibility {
    std::vector<Word> table;
    std::vector<int> offset;

    void build(int i, int j) {
        const int d = std::abs(i - j), e = n - 1 - i - j;
        std::vector<int> memo(space, -1);
        for (Mask x : cols[i].option) {
            Mask endpoints = x & (neighbors(x, d) | neighbors(x, e));
            int& start = memo[endpoints];
            if (start < 0) {
                start = int(table.size());
                table.resize(start + cols[j].blocks);
                for (int k = 0; k < int(cols[j].option.size()); ++k) {
                    Mask common = endpoints & cols[j].option[k];
                    if (!clash(common, d) && !clash(common, e))
                        table[start + k / 64] |= Word{1} << (k % 64);
                }
            }
            offset.push_back(start);
        }
    }

    const Word* row(int k) const { return &table[offset[k]]; }
} compatible[h][h];

Choices allowed[h + 1][h];
Mask chosen[h];
int minimum;
unsigned long long hist[h * n + 1][h * n + 1]{};

// Count pairs outside the core whose left point can be added alone.
// An insertion is forbidden exactly when the other three corners exist.
int free_pairs() {
    int count = 0;
    for (int i = 0; i < h; ++i) {
        Mask forbidden = 0;
        for (int j = 0; j < h; ++j) {
            Mask common = chosen[i] & chosen[j];
            Mask hit = neighbors(common, n - 1 - i - j);
            if (i != j) hit |= neighbors(common, std::abs(i - j));
            forbidden |= chosen[j] & hit;
        }
        if (forbidden & chosen[i]) std::abort();  // A square in the core.
        count += n - std::popcount(forbidden | chosen[i]);
    }
    return count;
}

// Slack above the threshold is computed from independent column maxima.
// After choosing a column, charge each drop in these maxima exactly once.
void search(int depth, int total, int slack) {
    if (depth == h) {
        if (total != minimum + slack) std::abort();
        int q = free_pairs();
        ++hist[total][q];
        if (total >= 49 || n < 14) {
            std::printf("%d %d", total, q);
            for (Mask x : chosen) std::printf(" %u", x);
            std::puts("");
        }
        return;
    }
    const int i = order[depth];
    int best[h]{};
    for (int t = depth; t < h; ++t) {
        int j = order[t];
        best[j] = cols[j].size[allowed[depth][j].first()];
    }
    for (int w = 0; w < cols[i].blocks; ++w) {
        for (Word bits = allowed[depth][i].bits[w]; bits; bits &= bits - 1) {
            int k = 64 * w + std::countr_zero(bits);
            int size = cols[i].size[k];
            int left = slack + size - best[i];
            if (left < 0) return;  // All later choices are at most this large.

            // Test the threshold before copying the remaining bitsets.
            for (int t = depth + 1; t < h; ++t) {
                int j = order[t];
                int limit = cols[j].end[std::max(0, best[j] - left)];
                const Word* a = allowed[depth][j].bits;
                const Word* b = compatible[i][j].row(k);
                int r = 0;
                while (r * 64 < limit && !(a[r] & b[r])) ++r;
                if (r * 64 >= limit) { left = -1; break; }
                int first = 64 * r + std::countr_zero(a[r] & b[r]);
                left -= best[j] - cols[j].size[first];
                if (left < 0) break;
            }
            if (left < 0) continue;
            for (int t = depth + 1; t < h; ++t) {
                int j = order[t];
                const Word* row = compatible[i][j].row(k);
                for (int r = 0; r < cols[j].blocks; ++r)
                    allowed[depth + 1][j].bits[r] = allowed[depth][j].bits[r] & row[r];
            }
            chosen[i] = cols[i].option[k];
            search(depth + 1, total + size, left);
        }
    }
}
}  // namespace

int main(int argc, char** argv) {
    std::string_view arg = argc == 2 ? argv[1] : "";
    const char* end = arg.data() + arg.size();
    auto result = std::from_chars(arg.data(), end, minimum);
    if (result.ec != std::errc{} || result.ptr != end ||
        minimum < (n == 14 ? 48 : 0) || minimum > n * h) {
        std::fprintf(stderr, "expected minimum pairs in [%d,%d]\n", n == 14 ? 48 : 0, n * h);
        return 2;
    }
    int bound = 0;
    for (int i = 0; i < h; ++i) {
        cols[i].build(i, allowed[0][i]);
        bound += cols[i].size[0];
    }
    for (int a = 0; a < h; ++a)
        for (int b = a + 1; b < h; ++b)
            compatible[order[a]][order[b]].build(order[a], order[b]);
    if (bound >= minimum) search(0, 0, bound - minimum);
    for (int p = minimum; p <= n * h; ++p)
        for (int q = 0; q <= n * h; ++q)
            if (hist[p][q]) std::fprintf(stderr, "%d %d %llu\n", p, q, hist[p][q]);
    return std::fflush(stdout) || std::ferror(stdout) || std::ferror(stderr);
}
