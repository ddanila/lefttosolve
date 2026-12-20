// Independent scan of Residual.pair. All quantities fit in int64_t for n <= 10^7.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::int64_t;
constexpr Integer limit = 10000000;
Integer square(Integer x) { return x*x; }
Integer fourth(Integer x) { return square(square(x)); }

Integer fourthRoot(Integer x) {
    Integer r = std::sqrt(std::sqrt(static_cast<double>(x)));
    while (fourth(r+1) <= x) ++r;
    while (fourth(r) > x) --r;
    return r;
}

std::vector<int> primes;
void sieve() {
    std::vector<bool> composite(limit+1);
    for (Integer p=2; p<=limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (Integer i=p*p; i<=limit; i+=p) composite[i] = true;
    }
}

// Require an odd exponent of a prime 1 mod 4 after removing factors of 2,
// or an odd exponent at 2, to exclude perfect squares as in residual.py.
bool twoSquares(Integer r) {
    if (!r) return false;
    bool nonsquare = false;
    for (Integer p : primes) {
        if (p*p > r) break;
        if (r%p) continue;
        bool odd = false;
        do {
            r /= p;
            odd = !odd;
        } while (r%p == 0);
        if (odd && p%4 == 3) return false;
        nonsquare |= odd;
    }
    return r%4 != 3 && (nonsquare || r>1);
}

int countPairs(Integer n, bool all) {
    Integer total = 5*n*n;
    int count = 0;
    Integer best = total;
    // Start near the midpoint of the two fourth-power contributions.
    Integer last = fourthRoot(total/9)/5;
    Integer mid = fourthRoot(total/18)/5;
    for (Integer j=0; j<last; ++j) {
        Integer k = 5*(1+(mid+j)%last);
        Integer q = 9*fourth(k);
        for (Integer h=fourthRoot(total-q); h>0; --h) {
            Integer d = total-q-fourth(h);
            if (4*d > std::min(q,fourth(h))) break;
            if (h%5 && d%4 == 0 && twoSquares(d/4)) {
                if (!all) return 1;
                ++count;
                best = std::min(best,d/4);
            }
        }
    }
    if (all) std::cout << n << " pairs " << count << " min R " << (count ? best : -1) << '\n';
    return count;
}

int main() {
    sieve();
    std::array<int, 16> misses{};
    Integer last = 0;
    int failed = 0;
    for (Integer n=1; n<=1000000; ++n) {
        if (n%4 && !countPairs(n,false)) {
            ++misses[n%16];
            last = n;
            ++failed;
        }
        if (n==100000 || n==1000000)
            std::cout << n << " misses " << failed << " last " << last << std::endl;
    }
    for (int c : misses) std::cout << c << ' ';
    std::cout << std::endl;
    for (Integer n : {13789,13790,100001,999999,1000001,2000003,5000005,9999999})
        countPairs(n,true);
}
