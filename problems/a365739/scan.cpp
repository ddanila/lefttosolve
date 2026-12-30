// A365739. Two exact implementations for all totient-chain prefixes.
// Build with g++ -std=c++20 -O3 -march=native -fopenmp scan.cpp -o scan
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using U = std::uint32_t;
using Wide = std::uint64_t;
using List = std::vector<U>;

constexpr U segment = 65536;
constexpr U strands = 4;
constexpr U limit = 1000000000;
constexpr U base = 31623;

List primes() {
    List out;
    for (U j = 2; j <= base; ++j) {
        bool ok = true;
        for (U p : out) {
            if (p*p > j) break;
            if (j % p == 0) { ok = false; break; }
        }
        if (ok) out.push_back(j);
    }
    return out;
}

// Divide off small prime powers and account for a remaining large prime.
// The second sieve instead removes each prime by testing consecutive powers.
template<bool powers>
void totients(U start, U stop, const List& ps, U *phi) {
    U rem[segment];
    for (U i = 0; i < stop - start; ++i) phi[i] = rem[i] = start + i;
    for (U p : ps) {
        if (p*p >= stop) break;
        U i = (p - start % p) % p;
        for (; i < stop-start; i += p) {
            phi[i] -= phi[i] / p;
            rem[i] /= p;
            if constexpr (!powers)
                while (rem[i] % p == 0) rem[i] /= p;
        }
        if constexpr (powers) {
            for (Wide q = Wide(p)*p; q < stop; q *= p) {
                for (Wide t = (start+q-1)/q*q; t < stop; t += q) rem[t-start] /= p;
            }
        }
    }
    for (U i = 0; i < stop-start; ++i)
        if (rem[i] > 1) phi[i] -= phi[i] / rem[i];
}

// For each length store the minimum possible final totient.
// A search starts at the last replacement position for a number in
// the same approximate value bucket. All bounds below are checked.
struct Tails {
    List val, hint;
    explicit Tails(U bound) : hint((bound >> 12)+1) {
        val.reserve(bound/16+1024);
    }
    U size() const { return static_cast<U>(val.size()); }

    template<bool indexed> void insert(U v) {
        if constexpr (!indexed) {
            auto it = std::upper_bound(val.begin(),val.end(),v);
            if (it == val.end()) val.push_back(v);
            else *it = v;
            return;
        }
        if (val.empty() || val.back() <= v) { val.push_back(v); return; }
        U lo = 0, hi = size()-1; // hi is strictly too large
        if constexpr (indexed) {
            U h = hint[v >> 12];
            if (val[h] <= v) {
                lo = h+1;
                for (U step = 16; lo+step < hi; step *= 4) {
                    if (val[lo+step] > v) { hi = lo+step; break; }
                    lo += step+1;
                }
            } else {
                hi = h;
                for (U step = 16; lo+step < hi; step *= 4) {
                    if (val[hi-step] <= v) { lo = hi-step+1; break; }
                    hi -= step;
                }
            }
        }
        while (lo < hi) {
            U m = lo + (hi-lo)/2;
            if (val[m] <= v) lo = m+1;
            else hi = m;
        }
        assert(val[lo] > v && (lo == 0 || val[lo-1] <= v));
        val[lo] = v;
        if constexpr (indexed) hint[v >> 12] = lo;
    }
};

// Last threshold below which a prefix-only replacement could lose the
// third term. If the total gap is below three return the cutoff itself.
U lastBad(U x, const List& all, const List& sub) {
    if (all.size() < sub.size()+3) return x;
    U last = all[2]-1;
    for (U i = 0; i < sub.size(); ++i)
        if (all[i+3] > sub[i]) last = all[i+3]-1;
    return last;
}

template<bool powers>
int run(U n) {
    const List ps = primes();
    List buffer(segment*strands);
    Tails a(n), b(n);
    U last = 0, power = 1, count = 0, lastExcess = 0;
    for (U first = 1; first <= n; first += segment*strands) {
        #pragma omp parallel for num_threads(4) schedule(static)
        for (U j = 0; j < strands; ++j) {
            U start = first + j * segment;
            if (start <= n)
                totients<powers>(start,std::min(n+1,start+segment),ps,buffer.data()+j*segment);
        }
        U upto = std::min(n+1,first+segment*strands);
        for (U x = first; x < upto; ++x) {
            U v = buffer[x-first];
            bool prime = x > 1 && v == x-1;
            count += prime;
            a.insert<!powers>(v);
            if (!prime) b.insert<!powers>(v);
            assert(a.size() >= b.size() && a.size() >= count);
            U gap = a.size() - b.size(), excess = a.size() - count;
            if (gap <= 2) last = x;
            if (excess != 64) lastExcess = x;
            if (x == power || x == n || x == 31956 || x == 31957 || x == 31951) {
                U bad = lastBad(x,a.val,b.val);
                std::printf("%u %u %u %u %u %u %u %u %u\n",x,count,a.size(),b.size(),
                    gap,excess,last,lastExcess,bad);
                std::fflush(stdout);
                if (power == x && power < limit) power *= 10;
            }
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    char *end = nullptr;
    auto bound = std::strtoul(argv[1], &end, 10);
    if (*end || bound < 1 || bound > limit) return 2;
    if (argv[2][0] == '1' && !argv[2][1]) return run<false>(bound);
    if (argv[2][0] == '2' && !argv[2][1]) return run<true>(bound);
    return 2;
}
