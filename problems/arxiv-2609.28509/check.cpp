// Exact finite comparison of the two forms in Hakimoglu-Brown 2609.28509v1,
// (1.3)-(1.7). The left side uses the signed combination. On the right
// use the Rogers-Ramanujan identities and Jacobi triple product as in R1.
// This computation gives no bound on a possible first discrepancy.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Coeff = mpz_class;
using Series = std::vector<Coeff>;
using Sparse = std::vector<std::pair<int, int>>;

static void divide(Series& f, int lowest, int step) {
    // Replace f by f/(1-q^step). Terms below lowest are zero.
    const int limit = static_cast<int>(f.size()) - 1;
    for (int i = lowest + step; i <= limit; ++i)
        f[i] += f[i-step];
}

static Series signed_side(int n) {
    Series z(n+1), w(n+1);
    int rmax = 0;
    while (3*(rmax+1)*(rmax+1) <= n) ++rmax;
    for (int r = rmax; r >= 0; --r) {
        const int base = 3*r*r;
        auto exponent = [=](int s) { return base + 31*r*s + 93*s*s; };
        int smax = 0;
        while (exponent(smax+1) <= n) ++smax;
        // Only positions at least base are read for this r.
        for (int k = base; k <= n; ++k) w[k] = 0;
        for (int s = smax; s >= 0; --s) {
            const int d = exponent(s);
            const int first = d+2+3*r+31*s;
            const int second = d+22+16*r+93*s;
            w[d] += 1;
            if (first <= n) w[first] += 1;
            if (second <= n) w[second] -= 1;
            if (s > 0) divide(w, d, 31*s);
        }
        for (int k = base; k <= n; ++k) z[k] += w[k];
        if (r > 0) divide(z, base, r);
    }
    return z;
}

// Euler product for a=3, b=1. The two Rogers-Ramanujan numerators
// have a=5 and b=1 (G) or b=3 (H).
static Sparse theta(int n, int a, int b, int scale) {
    Sparse v{{0,1}};
    for (int j = 1; scale*j*(a*j-b)/2 <= n; ++j) {
        for (int k : {-j,j}) {
            int e = scale*k*(a*k-b)/2;
            if (e <= n) v.emplace_back(e, j%2 ? -1 : 1);
        }
    }
    return v;
}

static Series times_euler(const Series& f, int scale) {
    int n = static_cast<int>(f.size())-1;
    Series y(n+1);
    for (auto [k,t] : theta(n,3,1,scale)) {
        for (int i = k; i <= n; ++i) {
            if (t == 1) y[i] += f[i-k];
            else y[i] -= f[i-k];
        }
    }
    return y;
}

static Series theta_side(int n) {
    Series y(n+1);
    auto add = [&](int shift, int sign, int b, int c) {
        auto second = theta(n,5,c,31);
        for (auto [i,s] : theta(n,5,b,1))
            for (auto [j,t] : second)
                if (i+j+shift <= n) y[i+j+shift] += sign*s*t;
    };
    add(0, 1,3,1);
    add(6,-1,1,3);
    return y;
}

int main(int argc, char** argv) {
    int n = 131072;
    if (argc > 2) throw std::invalid_argument("expected at most one cutoff");
    if (argc == 2) {
        const std::string arg = argv[1];
        const char* end = arg.data()+arg.size();
        auto [p, ec] = std::from_chars(arg.data(),end,n);
        if (ec != std::errc{} || p != end || n < 0 || n > 1000000)
            throw std::invalid_argument("expected a cutoff from 0 to 1000000");
    }
    const Series z = signed_side(n);
    const Series left = times_euler(times_euler(z,31),1);
    const Series right = theta_side(n);
    for (int j = 0; j <= n; ++j) {
        if (left[j] != right[j]) {
            std::cerr << "Mismatch at degree " << j << ' ' << left[j] << ' ' << right[j] << '\n';
            return 1;
        }
    }
    std::cout << "Matched degrees 0.." << n << " after multiplication by J(q)J(q^31)\n";
    for (int j : {0,1,2,6,9,22,300,2000,65536,131072}) {
        if (j <= n) std::cout << j << ' ' << z[j] << '\n';
    }
    if (n != 131072) std::cout << "end " << n << ' ' << z[n] << '\n';
}
