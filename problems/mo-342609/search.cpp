// Search the odd square case of MO 342609. All arithmetic fits int64_t
// for roots <= 50 million (sigma(u) <= u (1 + log u)).
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using I = std::int64_t;
struct Factor { I p; int exponent; };
struct Kernel {
    Factor factors[12];
    int count = 0;
    I u, phi, sigma = 1;

    Kernel(I root, const std::vector<int>& least) : u(root*root), phi(u) {
        while (root > 1) {
            I p = least[root] ? least[root] : root;
            phi -= phi/p;
            int e = 0;
            I sum = 1;
            do {
                root /= p;
                e += 2;
                sum = (sum*p + 1)*p + 1;
            } while (root % p == 0);
            factors[count++] = {p,e};
            sigma *= sum;
        }
    }

    // Enumerate the cofactor u/n. If n is already too small, all
    // further divisions can only decrease n + phi(n).
    I witness(int i, I n, I tot, I target) const {
        if (n + tot < target || n == 1) return 0;
        if (n + tot == target) return n;
        if (i == count) return 0;
        auto [p,e] = factors[i];
        for (int j=0; j<=e && n+tot>=target; ++j) {
            if (I result = witness(i+1,n,tot,target)) return result;
            if (j < e) {
                n /= p;
                tot /= (j+1 == e ? p-1 : p);
            }
        }
        return 0;
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    I limit = std::stoll(argv[1]);
    if (limit < 1 || limit > 50000000) return 2;
    std::vector<int> least(limit+1);
    for (I p=3; p*p<=limit; p+=2)
        if (!least[p])
            for (I i=p*p; i<=limit; i+=2*p)
                if (!least[i]) least[i] = p;
    I tested=0, hits=0;
    for (I root=3; root<=limit; root+=2) {
        Kernel k(root,least);
        I delta = k.sigma - k.u - k.phi;
        if (delta < 0) continue;
        if (delta == 0) {
            std::cout << "diagonal u=" << k.u << '\n';
            ++hits;
            continue;
        }
        // A proper divisor has n + phi(n) < sigma(u)/2.
        // Only the largest power of two below sigma(u)/delta can work.
        I q=1;
        while (2*q*delta < k.sigma) q*=2;
        if (q == 1) continue;
        I target = k.sigma - q*delta;
        if (target > 2*(k.u/k.factors[0].p)) continue;
        ++tested;
        if (I n = k.witness(0,k.u,k.phi,target)) {
            std::cout << "n=" << n << " R=" << q/2 << "*" << k.u/n << '\n';
            ++hits;
        }
    }
    std::cout << "root limit " << limit << ", candidate pairs " << tested
              << ", hits " << hits << '\n';
    return 0;
}
