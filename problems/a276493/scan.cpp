// Scan dyadic intervals for prime divisors of 2^(2^127-1) + 2^128 - 5.
// Build with g++ -std=c++17 -O3 -march=native -fopenmp scan.cpp -o scan
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>

using U = uint64_t;
using Wide = __uint128_t;
constexpr Wide R = Wide(1) << 64;
constexpr Wide x = (Wide(1) << 127) - 1;

// For odd p < 2^40 and z < pR, return z/R modulo p in [0,2p).
inline U reduce(Wide z, U p, U neg_inv) {
    U m = U(z) * neg_inv;
    return (z + Wide(m) * p) >> 64;
}

// Independent check by ordinary modular multiplication, without reducing x.
U reference(U p) {
    U v = 1;
    for (int i = 0; i < 127; ++i) v = (Wide(v) * v * 2) % p;
    return (v + 2 * U(x % p) + p - 3) % p;
}

constexpr int lanes = 4;
void test(const std::array<U, lanes>& primes, int bits, int count) {
    U inv[lanes], exponent[lanes], y[lanes];
    for (int i = 0; i < lanes; ++i) {
        U p = primes[i];
        U a = (3 * p) ^ 2; // inverse mod 32
        for (int j = 0; j < 4; ++j) a *= 2 - p * a;
        inv[i] = -a;
        exponent[i] = x % (p - 1);
        y[i] = R % p;
    }
    for (int j = bits - 1; j >= 0; --j) {
        for (int i = 0; i < lanes; ++i) {
            // y < 4p, so y^2 < 16p^2 < pR.
            U v = reduce(Wide(y[i]) * y[i], primes[i], inv[i]);
            y[i] = v << ((exponent[i] >> j) & 1);
        }
    }
    for (int i = 0; i < count; ++i) {
        U p = primes[i];
        U v = reduce(y[i], p, inv[i]);
        U residue = (v + 2 * U(x % p) + p - 3) % p;
        if ((!residue || bits <= 22 || (p & 16383) == 1) && residue != reference(p)) {
            std::fprintf(stderr, "Mismatch at %lu\n", p);
            std::abort();
        }
        if (!residue) {
            std::printf("Factor %lu\n", p);
            std::fflush(stdout);
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int first = std::atoi(argv[1]), last = std::atoi(argv[2]);
    if (first < 2 || last > 40 || first >= last) return 2;
    constexpr int limit = 1 << 20;
    std::vector<bool> composite(limit);
    std::vector<int> primes;
    for (int p = 3; p < limit; p += 2) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (U j = U(p)*p; j < limit; j += 2*p) composite[j] = true;
    }
    constexpr U span = 1 << 20;
    for (int b = first; b < last; ++b) {
        double start = omp_get_wtime();
        U total = 0, end = U(2) << b;
        #pragma omp parallel for schedule(dynamic) reduction(+:total) num_threads(4)
        for (U lo = U(1) << b; lo < end; lo += span) {
            U hi = std::min(lo + span, end);
            std::vector<unsigned char> marked((hi-lo)/2);
            for (U p : primes) {
                if (p*p >= hi) break;
                U j = std::max(p*p, ((lo+p-1)/p)*p);
                if (!(j & 1)) j += p;
                for (; j < hi; j += 2*p) marked[(j-lo)/2] = 1;
            }
            std::array<U, lanes> group;
            group.fill(3);
            int size = 0;
            for (U i = 0; i < marked.size(); ++i) {
                if (marked[i]) continue;
                ++total;
                group[size++] = lo + 2*i + 1;
                if (size == lanes) {
                    test(group, b+1, size);
                    size = 0;
                }
            }
            if (size) test(group, b+1, size);
        }
        std::printf("[2^%d, 2^%d) %lu primes %.2f s\n", b, b+1, total, omp_get_wtime()-start);
        std::fflush(stdout);
    }
}
