#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = int64_t;
using Poly = std::vector<I>;
constexpr I p = 1000000007;
constexpr int limit = 100000;
std::vector<bool> composite(4*limit+4);

I inverse(I a) {
    if (!a) throw std::runtime_error("zero pivot");
    I r = 1;
    for (I e = p-2; e; e /= 2) {
        if (e % 2) r = r*a % p;
        a = a*a % p;
    }
    return r;
}

I moment(int i) { return !composite[2*i+3]; }

// Solve H_n c = -(s_n,...,s_{2n-1}) and return the monic polynomial.
Poly initial(int n, I &det) {
    std::vector<Poly> a(n, Poly(n+1));
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) a[i][j] = moment(i+j);
        a[i][n] = p-moment(i+n);
    }
    det = 1;
    for (int i = 0; i < n; ++i) {
        int k = i;
        while (k < n && !a[k][i]) ++k;
        if (k == n) throw std::runtime_error("singular seed");
        if (k != i) { std::swap(a[i],a[k]); det = p-det; }
        det = det*a[i][i] % p;
        I inv = inverse(a[i][i]);
        for (auto &x : a[i]) x = x*inv % p;
        for (int j = 0; j < n; ++j) if (j != i) {
            I b = a[j][i];
            for (int l = i; l <= n; ++l)
                a[j][l] = (a[j][l]+p-b*a[i][l]%p)%p;
        }
    }
    Poly c(limit+1);
    c[n] = 1;
    for (int i = 0; i < n; ++i) c[i] = a[i][n];
    return c;
}

int main() {
    for (int i = 2; i*i < int(composite.size()); ++i)
        if (!composite[i])
            for (int j = i*i; j < int(composite.size()); j += i) composite[j] = true;
    I d8, det;
    auto prev = initial(8,d8), cur = initial(9,det);
    Poly next(limit+1), s(2*limit+1);
    for (int i = 0; i <= 2*limit; ++i) s[i] = moment(i);
    I last = det*inverse(d8)%p;
    std::cout << 8 << ' ' << d8 << '\n' << 9 << ' ' << det << '\n';
    for (int n = 9; n < limit; ++n) {
        I h = 0, t = 0;
        for (int j = 0; j <= n; ++j) {
            h += cur[j]*s[n+j];
            t += cur[j]*s[n+j+1];
        }
        h %= p;
        det = det*h%p;
        if (!det) { std::cerr << "zero residue at " << n+1 << '\n'; return 1; }
        std::cout << n+1 << ' ' << det << '\n';
        I alpha = (t%p*inverse(h)+cur[n-1])%p, beta = h*inverse(last)%p;
        last = h;
        for (int j = 0; j <= n; ++j) {
            I sum = (p-alpha)*cur[j] + (p-beta)*prev[j];
            next[j] = (sum + (j ? cur[j-1] : 0))%p;
        }
        next[n+1] = 1;
        prev.swap(cur);
        cur.swap(next);
    }
}
