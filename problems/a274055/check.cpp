// Check the index conditions for A272611 and A272612, the barrier
// of #2423622, and both nested reductions by @MonMothma1ABY.
#include <cassert>
#include <cstdio>
#include <vector>

struct Pair {
    int f, g;
};

int main() {
    constexpr int limit = 250000000;
    std::vector<Pair> q(limit + 1, {1, 1});
    auto t = [&](int i) { return i < 1 ? 0 : i - q[i - 1].f; };
    auto y = [&](int i) { return i < 1 ? 0 : i - q[i].f; };
    auto loss = [&](int i) -> long long {
        if (t(i) < 6) return 0;
        return 9LL * q[i - 1].g - 20LL * q[y(t(i))].g;
    };
    int losses = 0, pairs = 0, last = 0;
    for (int i = 2; i <= limit; ++i) {
        const int x = t(i);
        assert(0 < x && x < i);
        q[i].f = q[x].f + q[i - 1].g;
        const int p = y(i);
        assert(0 <= p && p < i);
        q[i].g = q[p].g + q[x].g;
        assert(q[i].g <= i && q[i].g <= p + 3);
        if (i >= 211) {
            assert(20LL*q[x].g <= 9LL*q[i].f);
            assert(20LL*q[x].g <= 11LL*p);
        }
        if (i < 6 || loss(i) >= 0) continue;
        ++losses;
        const auto s = loss(i) + loss(x);
        const int u = t(x);
        const auto b = 23LL * q[u > 0 ? u - 1 : 0].g;
        assert(5*s + b >= 0);
        if (s >= 0) continue;
        ++pairs;
        last = i;
        assert(b <= 5*(loss(u) + loss(t(u))));
    }
    std::printf("%d indices, %d losses, %d double losses, last %d\n",
                limit, losses, pairs, last);
}
