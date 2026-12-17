// Enumerate six-term sums, then shift their bitset by each seventh term.
// Two index sums are dyadic, the third may also be three times a power of two.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <utility>
#include <vector>

using I = long long;
constexpr I limit = 300'000'000;
I oct(I x) { return x * (2*x*x + 1) / 3; }

int main() {
    using Pair = std::pair<I,I>; // contribution, index sum
    std::vector<Pair> dyadic{{0,0}}, all;
    for (I m : {1,3})
        for (I s = m; 2*oct(s/2) <= limit; s *= 2)
            for (I x = 0; x <= s/2; ++x) {
                I y = oct(x) + oct(s-x);
                if (y <= limit) (m == 1 ? dyadic : all).emplace_back(y,s);
            }
    std::sort(dyadic.begin(),dyadic.end());
    all.insert(all.end(),dyadic.begin(),dyadic.end());
    std::sort(all.begin(),all.end());

    for (I ratio : {2,3,4,6,8}) {
        std::vector<uint64_t> six(limit/64+2), seven(six.size());
        for (auto [x,a] : dyadic) for (auto [y,b] : dyadic) {
            if (y > x || x+y > limit) break;
            for (auto [z,c] : all) {
                I n = x+y+z;
                if (n > limit) break;
                if (ratio && (!a || !b || !c ||
                    std::max({a,b,c}) > ratio * std::min({a,b,c}))) continue;
                six[n/64] |= 1ULL << (n%64);
            }
        }
        for (I t = 0; oct(t) <= limit; ++t) {
            I d = oct(t)/64, r = oct(t)%64;
            for (I i = 0; i+d <= limit/64; ++i) {
                seven[i+d] |= six[i] << r;
                if (r) seven[i+d+1] |= six[i] >> (64-r);
            }
        }
        I gaps = 0, first = 0, last = 0;
        for (I n = 2001; n <= limit; ++n)
            if (!(seven[n/64] >> (n%64) & 1)) {
                if (!gaps++) first = n;
                last = n;
            }
        std::printf("ratio %lld gaps %lld first %lld last %lld\n",ratio,gaps,first,last);
        std::fflush(stdout);
        if (!gaps) break;
    }
}
