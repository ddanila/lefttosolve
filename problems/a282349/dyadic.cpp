// Compare independent dyadic pair sums with the odd-index-sum family.
#include <cassert>
#include <cstdio>
#include <vector>

constexpr int limit = 20'000'000;
constexpr int first = 2001;
int oct(int t) { return t * (2*t*t + 1) / 3; }

int main() {
    std::vector<int> single;
    for (int t = 0; oct(t) <= limit; ++t) single.push_back(oct(t));
    const int last = static_cast<int>(single.size()) - 1;
    std::vector<std::vector<int>> pairs{{0}};
    auto append = [&](int a) {
        pairs.emplace_back();
        for (int j = 0; j <= a/2; ++j)
            if (a-j <= last) pairs.back().push_back(oct(j) + oct(a-j));
    };
    for (int a = 1; a <= 2*last; a *= 2) append(a);
    std::vector<bool> hit(limit+1);
    for (size_t i = 0; i < pairs.size(); ++i)
        for (size_t j = i; j < pairs.size(); ++j)
            for (size_t k = j; k < pairs.size(); ++k)
                for (int x : pairs[i]) for (int y : pairs[j]) for (int z : pairs[k])
                    for (int t : single) {
                        int n = x+y+z+t;
                        if (n > limit) break;
                        hit[n] = true;
                    }
    std::vector<int> gaps;
    for (int n = first; n <= limit; ++n)
        if (!hit[n]) gaps.push_back(n);
    assert(!gaps.empty());
    std::printf("Dyadic gaps %zu, first %d, last %d\n", gaps.size(), gaps.front(), gaps.back());

    auto mixed = hit;
    // HalfCenters.represent: r = 8j+3 <= a^2, a odd.
    for (int a = 3; a <= 2*last; a += 2)
        for (int r = 3; r <= a*a; r += 8)
            for (int t : single) {
                int n = t + a*(a*a+2+r)/2;
                if (n > limit) break;
                hit[n] = true;
            }
    int left = 0;
    for (int n : gaps) if (!hit[n]) {
        if (left < 10) std::printf("%d ", n);
        ++left;
    }
    std::printf("\nRemaining after half centers %d\n", left);

    // Independent second experiment. Keep two dyadic pairs and allow
    // the third index sum to be three times a power of two.
    const size_t split = pairs.size();
    for (int a = 3; a <= 2*last; a *= 2) append(a);
    for (size_t i = 0; i < split; ++i)
        for (size_t j = i; j < split; ++j)
            for (size_t k = split; k < pairs.size(); ++k)
                for (int x : pairs[i]) for (int y : pairs[j]) for (int z : pairs[k])
                    for (int t : single) {
                        int n = x+y+z+t;
                        if (n > limit) break;
                        mixed[n] = true;
                    }
    int missing = 0;
    for (int n : gaps) if (!mixed[n]) ++missing;
    std::printf("Remaining after tripled pair %d\n", missing);
    return missing != 0;
}
