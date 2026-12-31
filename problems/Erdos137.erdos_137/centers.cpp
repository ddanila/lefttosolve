// Finite part of Xiru An, Proposition 2, given the bound in (2.4).
// Build with g++ -O3 -std=c++20 -fopenmp centers.cpp -lgmpxx -lgmp
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <gmpxx.h>
#include <numeric>
#include <vector>

using U = uint64_t;
using Wide = __uint128_t;

struct Prime {
    U p, reciprocal, last;
    // Divisibility by p in the full 64-bit range. The product below
    // wraps modulo 2^64. Its value for multiples is the exact quotient.
    explicit Prime(U q) : p(q), reciprocal(1), last(UINT64_MAX / q) {
        for (int i = 0; i < 6; ++i) reciprocal *= 2 - p * reciprocal;
        assert(reciprocal * p == 1);
    }
};
std::vector<Prime> primes;

// Once all remaining prime divisors are >= p and m < p^5,
// a powerful cofactor has to be a square or a cube. Otherwise a
// third power and another square would already contribute >= p^5.
bool square_or_cube(Wide m) {
    U r = std::sqrt(static_cast<long double>(m));
    while (Wide(r)*r > m) --r;
    while (Wide(r+1)*(r+1) <= m) ++r;
    if (Wide(r)*r == m) return true;
    U s = std::cbrt(static_cast<long double>(m));
    while (Wide(s)*s*s > m) --s;
    while (Wide(s+1)*(s+1)*(s+1) <= m) ++s;
    return Wide(s)*s*s == m;
}

bool weak(Wide n) {
    assert(n && n <= (Wide(1)<<68) + 1);
    while (!(n & 1)) n >>= 1;
    while (n % 3 == 0) n /= 3;
    unsigned i = 0;
    for (; n > UINT64_MAX; ++i) {
        U p = primes[i].p;
        if (Wide(p)*p*p*p*p > n) return square_or_cube(n);
        if (n % p) continue;
        n /= p;
        if (n % p) return false;
        do n /= p; while (n % p == 0);
    }
    U m = n;
    if (m == 1) return true;
    for (; i < primes.size(); ++i) {
        const auto& q = primes[i];
        if (U(q.p*q.p)*q.p*q.p > m/q.p) return square_or_cube(m);
        U b = m * q.reciprocal;
        if (b > q.last) continue;
        m = b;
        if (m * q.reciprocal > q.last) return false;
        do m *= q.reciprocal; while (m * q.reciprocal <= q.last);
        if (m == 1) return true;
    }
    std::abort();
}

constexpr unsigned B[3][3] = {{671,585,421},{617,530,367},{513,427,264}};
struct Row {
    U t, c, maxX;
    unsigned mask;
};

std::vector<Row> plans() {
    std::vector<Row> out;
    for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = 0; j < 3; ++j)
    for (U e : {1,2,3,6}) {
        unsigned mask = 0;
        for (U r = 0; r < 6; ++r)
            if ((e*r%2==0) == (i==2) && (e*r%3==0) == (j==2))
                mask |= 1U << r;
        if (!mask) continue;
        const U c = (i==1 ? 2 : 1) * (j==1 ? 3 : 1) * e*e*e;
        for (U t = 1; t < 32768; ++t) {
            if (std::gcd(t,U(6)) != 1 || c*t == 1) continue;
            // N = c*t^3*x^2. The two upper bounds in (2.4) form a union.
            const U a = c*t*t*t;
            mpz_class z = mpz_class(1) << B[i][j];
            mpz_root(z.get_mpz_t(), z.get_mpz_t(), 5);
            z /= t*t*t;
            z = sqrt(z);
            if (z < (mpz_class(1)<<44)) z = mpz_class(1)<<44;
            z /= a;
            z = sqrt(z);
            assert(z.fits_ulong_p());
            U m = z.get_ui();
            out.push_back({t, c, m, mask});
        }
    }
    return out;
}

void check_small() {
    constexpr int L = 1000000;
    std::vector<bool> w(L+1,true);
    // Independent sieve for the first million values.
    std::vector<bool> composite(L+1);
    for (int p=2;p<=L;++p) if (!composite[p]) {
        for (int j=p+p;j<=L;j+=p) composite[j]=true;
        if (p>=5) for (int j=p;j<=L;j+=p)
            if ((j/p)%p != 0) w[j]=false;
    }
    for (int m=1;m<=L;++m) assert(w[m]==weak(m));
    // Exercise both the wide and narrow paths.
    Wide y=(Wide(1)<<33)+1;
    assert(weak(y*y));
    Wide z=(Wide(1)<<32)+1;
    assert(!weak(5*z*z));
    assert(weak(Wide(1)<<68));
    assert(weak(Wide(5)*5*5*7*7));
}

int main() {
    for (U p=5;p<=15000;p+=2) {
        bool ok=true;
        for (U j=3;j*j<=p;j+=2) if (p%j==0) { ok=false; break; }
        if (ok) primes.emplace_back(p);
    }
    check_small();
    U p = primes.back().p;
    assert(Wide(p)*p*p*p*p > (Wide(1)<<68) + 1);
    auto rows=plans();
    struct Task {U a, lo, hi; unsigned mask;};
    std::vector<Task> tasks;
    constexpr U chunk=200000;
    for (auto [t,c,m,mask] : rows)
        for (U x=1;x<=m;x+=chunk)
            tasks.push_back({c*t*t*t,x,std::min(m,x+chunk-1),mask});
    U count=0, squares=0;
    unsigned seen=0;
    #pragma omp parallel for schedule(dynamic, 1) num_threads(4) reduction(+:count) reduction(|:seen)
    for (size_t j=0;j<tasks.size();++j) {
        auto [a,lo,hi,mask]=tasks[j];
        for (U x=lo;x<=hi;++x) {
            if (!(mask & (1U << (x%6)))) continue;
            ++count;
            Wide n=Wide(a)*x*x;
            assert(n>=2 && n <= (Wide(1)<<68));
            if (!weak(n-1) || !weak(n+1)) continue;
            assert(n==2 || n==3);
            seen |= 1U << unsigned(n);
        }
    }
    std::printf("Nonunit coefficient: %lu cases, mask %u\n",count,seen);
    std::fflush(stdout);
    assert(count==879147826 && seen==12);
    // If N = x^2, then x-1 and x+1 inherit weakness from N-1.
    // Parametrize x-1 = d*f^2*g^3 with d in {1,2,3,6}.
    seen=0;
    #pragma omp parallel for schedule(dynamic, 1) num_threads(4) reduction(+:squares) reduction(|:seen)
    for (U g=1;g<=2580;++g) {
        for (U d : {1,2,3,6}) {
            U a=d*g*g*g;
            for (U f=1;f<=131072;++f) {
                Wide v=Wide(a)*f*f;
                if (v>=(1UL<<34)) break;
                U x=1+U(v);
                ++squares;
                if (!weak(x+1) || !weak(Wide(x)*x+1)) continue;
                assert(x==7);
                seen|=1;
            }
        }
    }
    assert(squares==902840 && seen==1);
    std::printf("Unit coefficient: %lu cases, only x = 7\n",squares);
}
