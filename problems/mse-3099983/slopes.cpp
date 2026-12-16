// Emit the edges that could participate in a three-edge simple path.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;

// Newton iteration doubles the number of correct bits of an odd inverse.
Word inverse(Word x) {
    Word y = x;
    for (int i = 0; i < 6; ++i) y *= 2 - x*y;
    return y;
}

// Multiplicative map into the units modulo 2^64. Hash collisions can
// retain extra candidates. The Python pass rebuilds the exact graph.
Word key(Word x) {
    Word y = 1;
    while (!(x & 1)) {
        x >>= 1;
        y *= 0x2a197a9a035817dfULL;
    }
    return x*y;
}

struct Slope {
    int x, y;
    Word direct, reciprocal;
    Slope(int a, int b) : x(std::max(a,b)), y(std::min(a,b)),
        direct(key(x)*inverse(key(y))), reciprocal(inverse(direct)) {}
};

int main() {
    constexpr int limit = 20000;
    std::vector<bool> smooth(2*limit+1);
    for (int i = 1; i <= 2*limit; ++i) {
        int x = i;
        for (int j = 2; j <= 61; ++j)
            while (x%j == 0) x /= j;
        smooth[i] = x == 1;
    }
    std::vector<Slope> slopes;
    for (int m = 2; m <= limit; ++m) {
        if (!smooth[m]) continue;
        for (int n = 1; n < m; ++n)
            if (smooth[n] && smooth[m+n] && smooth[m-n] &&
                (m-n)%2 && std::gcd(m,n) == 1)
                slopes.emplace_back(m*m-n*n, 2*m*n);
    }
    std::cerr << slopes.size() << " slopes\n";
    auto scan = [&](auto visit) {
        for (size_t i = 0; i < slopes.size(); ++i)
            for (size_t j = 0; j < i; ++j) {
                auto a = slopes[i], b = slopes[j];
                Word x = std::min(a.direct*b.direct, a.reciprocal*b.reciprocal);
                Word y = std::min(a.direct*b.reciprocal, a.reciprocal*b.direct);
                visit(x,y,a,b);
            }
    };
    std::vector<Word> ends;
    ends.reserve(slopes.size()*slopes.size());
    scan([&](Word x, Word y, Slope, Slope) {
        ends.push_back(x);
        ends.push_back(y);
    });
    std::sort(ends.begin(), ends.end());
    std::unordered_set<Word> repeated, middle;
    for (size_t i = 1; i < ends.size(); ++i)
        if (ends[i] == ends[i-1]) repeated.insert(ends[i]);
    scan([&](Word x, Word y, Slope, Slope) {
        if (repeated.count(x) && repeated.count(y)) {
            middle.insert(x);
            middle.insert(y);
        }
    });
    scan([&](Word x, Word y, Slope a, Slope b) {
        if (middle.count(x) || middle.count(y))
            std::cout << a.x << ' ' << a.y << ' ' << b.x << ' ' << b.y << '\n';
    });
}
