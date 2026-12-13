// Witness finder for A337366. Input rows: index, cube-free part B,
// then candidate divisors t of the extracted cube root, terminated by 0.
// Outputs the first verified x^3+y^3+z^3 = B*t^3 per row, or "miss".
// No negative result from this search enters the Lean certificates.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

using U = unsigned __int128;
using I = std::int64_t;
using List = std::vector<int>;

U cube(U x) { return x*x*x; }
I power(I x, int n, int p) {
    I r = 1;
    for (; n; n /= 2, x = x*x%p) if (n%2) r = r*x%p;
    return r;
}

// Find a cube root by correcting in the 3-primary subgroup.
List roots(int a, int p) {
    if (!a || p == 3) return {a};
    if (p%3 == 2) return {int(power(a,(2*p-1)/3,p))};
    if (power(a,(p-1)/3,p) != 1) return {};
    int m = p-1;
    while (m%3 == 0) m /= 3;
    int g = 2;
    while (power(g,(p-1)/3,p) == 1) ++g;
    I h = power(g,m,p), z = power(g,(p-1)/3,p);
    I x = power(a,(1+m*(m%3 == 1 ? 2 : 1))/3,p);
    while (x*x%p*x%p != a) x = x*h%p;
    return {int(x),int(x*z%p),int(x*z%p*z%p)};
}

I inverse(I a, I b) {
    I m = b, u = 1, v = 0;
    while (b) {
        I q = a/b;
        a -= b*q; std::swap(a,b);
        u -= v*q; std::swap(u,v);
    }
    assert(a == 1);
    return u < 0 ? u+m : u;
}

bool search(int index, int t, U n) {
    int first = int(std::cbrt(double(n)));
    while (cube(first) < n) ++first;
    while (cube(first-1) >= n) --first;
    int limit = int(std::cbrt(double(4*n)));
    while (cube(limit) > 4*n) --limit;
    while (cube(limit+1) <= 4*n) ++limit;
    // For each prime power, lift all roots one digit at a time.
    std::vector<int> spf(limit+1);
    std::vector<List> table(limit+1);
    for (int p = 2; p <= limit; ++p) {
        if (spf[p]) continue;
        for (int j = p; j <= limit; j += p) if (!spf[j]) spf[j] = p;
        table[p] = roots(int(n%p),p);
        for (I q = p; q*p <= limit; q *= p)
            for (int r : table[q])
                for (I x = r; x < q*p; x += q)
                    if (cube(x)%(q*p) == n%(q*p)) table[q*p].push_back(int(x));
    }
    List rs, next;
    for (int d = first; d <= limit; ++d) {
        // Combine roots of x^3 = n modulo the prime powers in d.
        // The small root x is less than d, hence a single residue suffices.
        int k = d, m = 1;
        rs.assign(1,0);
        while (k > 1 && !rs.empty()) {
            int p = spf[k], q = 1;
            do { q *= p; k /= p; } while (k%p == 0);
            if (table[q].empty()) break;
            I inv = inverse(m,q);
            next.clear();
            for (int x : rs)
                for (int y : table[q])
                    next.push_back(x + m*((y-x%q+q)*inv%q));
            m *= q;
            rs.swap(next);
        }
        if (m != d) continue;
        for (int x : rs) {
            if (2*x > d || cube(x) > n) continue;
            // d = y+z, w = z-y, x <= y <= z.
            I a = I(4*(n-cube(x))/d)-I(d)*d;
            if (a < 0 || a%3) continue;
            I w = I(std::sqrt(double(a/3)) + 0.5);
            if (w*w*3 != a || w+2*x > d) continue;
            I y = (d-w)/2, z = (d+w)/2;
            if (cube(x)+cube(y)+cube(z) != n) continue;
            std::cout << index << ' ' << t << ' ' << x << ' ' << y << ' ' << z << std::endl;
            return true;
        }
    }
    return false;
}
int main() {
    int i,t;
    std::uint64_t b;
    while (std::cin >> i >> b) {
        bool done = false;
        while (std::cin >> t && t) {
            if (!b || t < 1 || t > 10000 || b*cube(t) > cube(70000000)) return 2;
            if (!done) done = search(i,t,b*cube(t));
        }
        if (!done) std::cout << i << " miss" << std::endl;
    }
}
