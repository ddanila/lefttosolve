// Look for A400690 R2.H1. Each bit stands for one of the twenty blocks.
// Exclude only by a proper divisor or a failed Fermat test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <omp.h>

using U = std::uint64_t;
using M = std::uint32_t;
constexpr M full = (1u<<20)-1;
constexpr int base[] = {5,7,11,13,17,19,23,29,31,37,41,43};
constexpr int depth = sizeof(base)/sizeof(int);
constexpr int sieve_bound = 311;

struct Pair {
    M left, right;
    Pair meet(Pair s) const { return {left & s.left, right & s.right}; }
    bool valid() const { return (left | right) == full; }
};

struct Wheel {
    unsigned p;
    std::vector<Pair> mask;
    explicit Wheel(unsigned prime) : p(prime) {
        for (unsigned r=0; r<p; ++r) {
            Pair m{0,0};
            for (unsigned j=0; j<20; ++j) {
                unsigned v = (6*(r+j))%p;
                if (v!=1) m.left |= 1u<<j;
                if (v!=p-1) m.right |= 1u<<j;
            }
            mask.push_back(m);
        }
    }
};
std::vector<Wheel> wheels;

bool passes(U n) {
    U x = 1, y = 2;
    for (U e=n-1; e; e>>=1) {
        if (e&1) x = (__uint128_t)x*y % n;
        y = (__uint128_t)y*y % n;
    }
    return x == 1;
}

bool prime(U n) {
    // Called only on values 6z±1 with z > 10^6 and after small divisors.
    for (U d=5; d*d<=n; d+=6)
        if (n%d==0 || n%(d+2)==0) return false;
    return true;
}

struct Counts {
    U starts=0, tests=0, hits=0;
    void finish(U b, Pair s, int k) {
        ++starts;
        for (int i=k; i<int(wheels.size()); ++i) {
            const Wheel& w=wheels[i];
            s=s.meet(w.mask[b%w.p]);
            if (!s.valid()) return;
        }
        ++tests;
        // A failed base-2 Fermat test suffices to eliminate a candidate.
        // Delay trial division until all twenty blocks have survived.
        for (M bits : {s.left ^ s.right, s.left & s.right}) {
            while (bits) {
                unsigned j=__builtin_ctz(bits);
                M bit=1u<<j;
                U t=6*(b+j);
                if (!((s.left & bit) && passes(t-1)) &&
                    !((s.right & bit) && passes(t+1))) return;
                bits-=bit;
            }
        }
        std::array<U,20> primes;
        for (unsigned j=0; j<20; ++j) {
            U t=6*(b+j);
            if (prime(t-1)) primes[j]=t-1;
            else if (prime(t+1)) primes[j]=t+1;
            else return;
        }
        ++hits;
        #pragma omp critical
        {
            std::cout << "WITNESS " << b;
            for (U p : primes) std::cout << ' ' << p;
            std::cout << std::endl;
        }
    }
};

// Consecutive lifts b + j*step are tested against the next eight
// primes simultaneously. The same row applies to all b equal modulo p.
constexpr unsigned extra = 8;
constexpr unsigned width = 48;
struct alignas(64) Row { M l[width], r[width]; };
Row rows[extra][100];

template<int i, U step>
void prepare() {
    for (unsigned k=0; k<extra; ++k) {
        const Wheel& w=wheels[i+k];
        if (w.p>=100 || base[i]>int(width)) std::abort();
        for (unsigned t=0; t<w.p; ++t)
            for (unsigned j=0; j<width; ++j) {
                Pair v=w.mask[(t+step*j)%w.p];
                rows[k][t].l[j]=v.left;
                rows[k][t].r[j]=v.right;
            }
    }
}

template<int i, U step>
void batch(U b, Pair s, Counts& count) {
    Row out;
    for (unsigned j=0; j<width; ++j) {
        out.l[j]=s.left;
        out.r[j]=s.right;
    }
    for (unsigned k=0; k<extra; ++k) {
        const Row& row=rows[k][b%wheels[i+k].p];
        #pragma omp simd
        for (unsigned j=0; j<width; ++j) {
            out.l[j]&=row.l[j];
            out.r[j]&=row.r[j];
        }
    }
    U keep=0;
    #pragma omp simd reduction(|:keep)
    for (unsigned j=0; j<base[i]; ++j)
        if ((out.l[j]|out.r[j])==full) keep|=U(1)<<j;
    while (keep) {
        unsigned j=__builtin_ctzll(keep);
        if (b+j*step>1000000) count.finish(b+j*step,{out.l[j],out.r[j]},i+extra);
        keep&=keep-1;
    }
}

template<int i, int stop, U step>
void lift(U b, Pair s, Counts& count) {
    if constexpr (i == stop-1 && stop>=11) {
        batch<i,step>(b,s,count);
    } else if constexpr (i == stop) {
        if (b>1000000) count.finish(b,s,i);
    } else {
        constexpr unsigned p=base[i];
        const Pair* table=wheels[i].mask.data();
        unsigned r=b%p;
        for (unsigned j=0; j<p; ++j) {
            Pair next=s.meet(table[r]);
            if (next.valid()) lift<i+1,stop,step*p>(b+j*step,next,count);
            r+=step%p;
            if (r>=p) r-=p;
        }
    }
}

template<int stop> void scan() {
    if constexpr (stop>=11) {
        constexpr U step=[](){ U m=1; for (int i=0;i<stop-1;++i) m*=base[i]; return m; }();
        prepare<stop-1,step>();
    }
    U starts=0, tests=0, hits=0;
    constexpr unsigned first=5*7*11*13;
    int completed=0;
    #pragma omp parallel for schedule(dynamic) num_threads(4) reduction(+:starts,tests,hits)
    for (unsigned b=0;b<first;++b) {
        if (b%35<2 || b%35>14) continue;
        Pair s{full,full};
        for (int i=0;i<4;++i) s=s.meet(wheels[i].mask[b%base[i]]);
        if (!s.valid()) continue;
        Counts c;
        lift<4,stop,first>(b,s,c);
        starts+=c.starts; tests+=c.tests; hits+=c.hits;
        #pragma omp critical
        {
            if (++completed % 50==0) std::cerr << "prefix classes done: " << completed << '\n';
        }
    }
    U end=1;
    for (int i=0;i<stop;++i) end*=base[i];
    std::cout << "1000000 < b < " << end << " initial survivors " << starts
              << " primality stage " << tests << " witnesses " << hits << std::endl;
}

int main(int argc, char** argv) {
    for (int p=5; p<=sieve_bound; ++p) {
        bool ok=true;
        for (int d=2;d*d<=p;++d) if (p%d==0) ok=false;
        if (ok) wheels.emplace_back(p);
    }
    for (int i=0;i<depth;++i) if (wheels[i].p!=unsigned(base[i])) return 2;
    if (argc!=2) return 2;
    switch (std::atoi(argv[1])) {
        case 8: scan<8>(); break;
        case 9: scan<9>(); break;
        case 10: scan<10>(); break;
        case 11: scan<11>(); break;
        case 12: scan<12>(); break;
        default: return 2;
    }
}
