// The last step in R2 of A365740. Each line is a simultaneous prefix check.
// See README for the three recurrences and the nine output columns.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>

using std::vector;
using Nat = uint32_t;

struct Tails {
    // At index j, the smallest final totient of a chain with j labels.
    vector<Nat> values{0};

    Nat length() const { return values.size() - 1; }

    Nat next(Nat v) const {
        return std::upper_bound(values.begin(), values.end(), v) - values.begin();
    }

    void update(Nat j, Nat v) {
        if (j == values.size()) {
            values.push_back(v);
        } else {
            assert(values[j] > v);  // Reusing a color strictly decreases phi.
            values[j] = v;
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    char *end = nullptr;
    auto bound = std::strtoul(argv[1], &end, 10);
    if (*end || bound < 31957 || bound > 250000000) return 2;
    Nat n = bound;
    vector<Nat> phi(n + 1);
    std::iota(phi.begin(), phi.end(), 0u);
    for (Nat p = 2; p <= n; ++p) {
        if (phi[p] == p) {
            for (Nat j = p; j <= n; j += p) phi[j] -= phi[j] / p;
        }
    }

    vector<Nat> primes{0};
    Tails exact, noPhi, unrestricted;
    Nat last = 0, maxLoss = 0, changed = 0, firstShortage = 0;
    for (Nat y = 31957; y <= n; ++y) {
        Nat v = phi[y];
        if (v == y - 1) {
            primes.push_back(y);
        } else if ((y > 31983 || v > 30900) && (y > 32046 || v > 16006)) {
            Nat j = exact.next(v);
            if (j < primes.size() && v + 1 < primes[j]) exact.update(j, v);

            j = noPhi.next(v);
            if (j < primes.size()) noPhi.update(j, v);

            j = unrestricted.next(v);
            unrestricted.update(j, v);
            // Give color primes[j + 1] to y, skipping the initial prime 31957.
            if (j + 1 >= primes.size()) {
                if (!firstShortage) firstShortage = y;
            } else {
                assert(31957 < primes[j + 1] && primes[j + 1] < y);
            }
        }
        Nat count = primes.size() - 1;
        assert(exact.length() <= noPhi.length() && noPhi.length() <= unrestricted.length());
        if (exact.length() >= count) {
            std::printf("possible counterexample at %u, reconstruct the chain\n", y);
            return 1;
        }
        if (exact.length() != noPhi.length()) ++changed;
        if (count - exact.length() == 1) last = y;
        maxLoss = std::max(maxLoss, unrestricted.length() - exact.length());
        if (y == 32046 || y == 32296 || y == 420000 || y == 32723968 ||
            y % 10000000 == 0 || y == n) {
            std::printf("%u %u %u %u %u %u %u %u %u\n", y, count, exact.length(),
                        noPhi.length(), unrestricted.length(), last,
                        firstShortage, maxLoss, changed);
        }
    }
    return firstShortage ? 3 : 0;
}
