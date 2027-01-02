// Finite experiment for the local criterion in Local.lean, independent of Lean.
// Enumerate p -> q for primes 5 < p,q <= N and p | q^2 - chi_4(q).
// Then look for directed cycles. A cycle using a larger prime is out of scope.
#include <algorithm>
#include <cassert>
#include <charconv>
#include <cstdio>
#include <cstring>
#include <vector>

using std::vector;
using i64 = long long;

// Called only for primes p = 1 mod 4.
static int sqrt_minus_one(int p) {
    for (int base = 2; base < p; ++base) {
        i64 r = 1, x = base;
        for (int e = (p - 1) / 4; e; e >>= 1, x = x * x % p)
            if (e & 1) r = r * x % p;
        if (r * r % p == p - 1) return int(r);
    }
    return -1;
}

int main(int argc, char **argv) {
    int n = 0;
    if (argc == 2) {
        auto end = argv[1] + std::strlen(argv[1]);
        auto read = std::from_chars(argv[1], end, n);
        if (read.ptr != end || read.ec != std::errc{}) n = 0;
    }
    if (n < 7 || n > 240000000) {
        std::fprintf(stderr, "Expected an upper limit from 7 to 240000000.\n");
        return 2;
    }
    vector<bool> prime(n + 1, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p * p <= n; ++p)
        if (prime[p])
            for (int j = p * p; j <= n; j += p) prime[j] = false;

    vector<int> ps, id((n + 1) / 2, -1);
    for (int i = 7; i <= n; i += 2)
        if (prime[i]) {
            id[i / 2] = int(ps.size());
            ps.push_back(i);
        }

    vector<size_t> start;
    vector<int> dest;
    dest.reserve(ps.size() * 4);
    for (int p : ps) {
        start.push_back(dest.size());
        // p is odd. Start at the unique simultaneous residue mod 4p.
        auto strike = [&](int q, int residue) {
            while (q % 4 != residue) q += p;
            for (; q <= n; q += 4 * p)
                if (q > 5 && prime[q]) {
                    assert((i64(q) * q + (residue == 1 ? -1 : 1)) % p == 0);
                    dest.push_back(id[q / 2]);
                }
        };
        strike(1, 1);
        strike(p - 1, 1);
        if (p % 4 == 1) {
            int r = sqrt_minus_one(p);
            if (r < 0) return 3;
            strike(r, 3);
            strike(p - r, 3);
        }
        // Direct comparison of the entire neighbor list for small bounds.
        if (n <= 50000) {
            vector<int> expected;
            for (int q : ps)
                if ((i64(q) * q + (q % 4 == 1 ? -1 : 1)) % p == 0)
                    expected.push_back(id[q / 2]);
            vector<int> found(dest.begin() + start.back(), dest.end());
            std::sort(found.begin(), found.end());
            if (found != expected) return 4;
        }
    }
    start.push_back(dest.size());

    // -1 means unseen and -2 finished. Otherwise seen[x] is the position
    // of x on the active path. An edge to an active vertex closes a cycle.
    vector<int> trace, seen(ps.size(), -1);
    auto visit = [&](auto &visit, int x) -> bool {
        if (seen[x] == -2) return false;
        if (seen[x] >= 0) {
            std::printf("Cycle ");
            for (int i = seen[x]; i < int(trace.size()); ++i)
                std::printf("%d ", ps[trace[i]]);
            std::printf("back to %d\n", ps[x]);
            return true;
        }
        seen[x] = int(trace.size());
        trace.push_back(x);
        for (size_t i = start[x]; i < start[x + 1]; ++i)
            if (visit(visit, dest[i])) return true;
        trace.pop_back();
        seen[x] = -2;
        return false;
    };
    for (int i = int(ps.size()) - 1; i >= 0; --i)
        if (visit(visit, i)) return 1;
    std::printf("%d  %zu primes  %zu edges  no cycles\n", n, ps.size(), dest.size());
}
