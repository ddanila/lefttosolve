// Enumerate cycles entirely contained in [2, limit].
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U = uint64_t;

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const U limit = std::stoull(argv[1]);
    if (limit < 2 || limit > 500000000) return 2;
    std::vector<U> next(limit + 1);
    // Each multiple of p^j receives one copy of p^2 for this j.
    for (U p = 2; p <= limit; ++p) {
        if (next[p]) continue;
        for (U power = p; power <= limit; power *= p)
            for (U k = power; k <= limit; k += power)
                next[k] += p * p;
    }
    U fixed = 0, cycles = 0;
    for (U k = 2; k <= limit; ++k) {
        U &s = next[k];
        U r = std::sqrt(double(s));
        while (r * r > s) --r;
        while ((r + 1) * (r + 1) <= s) ++r;
        if (r * r == s) s = r;
        if (k == s) {
            ++fixed;
            if (r * r != k * k) std::cout << "composite fixed " << k << '\n';
        }
        if (k == s || s > limit) s = 0;
    }
    // Zero ends a walk. Only the current walk carries a mark.
    constexpr U mark = U(1) << 63;
    for (U start = 2; start <= limit; ++start) {
        U k = start;
        while (next[k] && next[k] < mark) {
            U n = next[k];
            next[k] |= mark;
            k = n;
        }
        if (next[k]) {
            ++cycles;
            U j = k;
            do {
                std::cout << j << ' ';
                j = next[j] ^ mark;
            } while (j != k);
            std::cout << '\n';
        }
        k = start;
        while (next[k]) {
            U n = next[k] ^ mark;
            next[k] = 0;
            k = n;
        }
    }
    std::cout << "limit " << limit << " fixed " << fixed
              << " nontrivial cycles " << cycles << '\n';
}
