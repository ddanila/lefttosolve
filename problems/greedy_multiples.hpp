#pragma once
#include <algorithm>
#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace greedy_multiples {
// A351497 starts with 1,2,3. A251413 starts with 1,3,5 and uses only odds.
// For each prime p of s, search multiples of p below the best candidate.
// A cursor (p,d) certifies that every earlier positive multiple of p is
// used or shares a factor with d. Only consult it for d dividing m.
template<int limit, bool odd_only, bool squarefree = false>
class Candidates {
    static constexpr int stride = odd_only ? 2 : 1;
    static_assert(limit > 5 && limit < 700000000);
    std::vector<int> factor, first;
    std::vector<bool> used;
    std::unordered_map<std::int64_t,int> cursor;

    static std::int64_t key(int p, int d) {
        return std::int64_t(d) * limit + p;
    }

    int improve(int p, int m, int best) {
        int &start = first[p];
        while (start < limit && used[start]) start += stride*p;
        int d = 1, y = start;
        while (y < best) {
            if (used[y]) {
                y += stride*p;
                continue;
            }
            int g = std::gcd(y, m);
            if (g == 1) {
                best = y;
                break;
            }
            // Enlarging d preserves the certificate. Its lcm divides m.
            if (d % g != 0) {
                if (d > 1) cursor[key(p,d)] = y;
                d = std::lcm(d, g);
                y = std::max(y, cursor[key(p,d)]);
            } else {
                y += stride*p;
            }
        }
        if (d > 1) cursor[key(p,d)] = y;
        return best;
    }

public:
    Candidates() : factor(limit), first(limit), used(limit) {
        for (int p = 2; p < limit; ++p) {
            if (factor[p]) continue;
            first[p] = p;
            if constexpr (squarefree) {
                const std::int64_t sq = std::int64_t(p) * p;
                for (auto k = sq; k < limit; k += sq) used[k] = true;
            }
            for (int y = p; y < limit; y += p) factor[y] = p;
        }
        used[1] = used[odd_only ? 5 : 2] = used[3] = true;
    }

    int largest_factor(int n) const { return factor.at(n); }

    // In squarefree mode this also includes all excluded nonsquarefree values.
    bool contains(int n) const { return used.at(n); }

    int take(int s, int m, bool audit) {
        int x = limit;
        for (int u = s; u > 1;) {
            int p = factor[u];
            do { u /= p; } while (u % p == 0);
            x = improve(p, m, x);
        }
        if (x >= limit || used[x] || std::gcd(x,s) <= 1 || std::gcd(x,m) != 1 ||
            (odd_only && x % 2 == 0))
            throw std::runtime_error("No valid candidate within sieve");
        if (audit) {
            for (int y = 1; y < x; y += stride)
                if (!used[y] && std::gcd(s,y) > 1 && std::gcd(m,y) == 1)
                    throw std::runtime_error("Missed smaller candidate");
        }
        used[x] = true;
        return x;
    }
};

} // namespace greedy_multiples
