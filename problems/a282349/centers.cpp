// Direct enumeration for A282349. Pair indices add to a, a, c.
// Every hit is computed from seven actual octahedral numbers.
#include <algorithm>
#include <cstdio>
#include <vector>

constexpr int limit = 20'000'000;
constexpr int first = 2001;

int oct(int x) {
    return x * (2*x*x + 1) / 3;
}

std::vector<int> pairs(int a) {
    std::vector<int> values;
    for (int i = 0; i <= a/2; ++i)
        values.push_back(oct(i) + oct(a-i));
    return values;
}

int main() {
    std::vector<int> singles;
    for (int t = 0; oct(t) <= limit; ++t) singles.push_back(oct(t));
    std::vector<bool> hit(limit + 1);
    // Each index is at most singles.size()-1, hence the pair sum bound.
    const int maxPair = 2 * (static_cast<int>(singles.size()) - 1);
    for (int a = 0; a <= maxPair; ++a) {
        const auto p = pairs(a);
        // A pair is minimized when its two indices are as close as possible.
        if (3 * p.back() > limit) break;
        // All three pairs have common index sum a. Sort the three pairs
        // to avoid repeating permutations, then deduplicate numeric sums.
        std::vector<int> sums;
        for (size_t i = 0; i < p.size(); ++i)
            for (size_t j = i; j < p.size(); ++j)
                for (size_t k = j; k < p.size(); ++k) {
                    const int s = p[i] + p[j] + p[k];
                    if (s <= limit) sums.push_back(s);
                }
        std::sort(sums.begin(), sums.end());
        sums.erase(std::unique(sums.begin(), sums.end()), sums.end());
        for (int s : sums)
            for (int v : singles) {
                if (s + v > limit) break;
                hit[s + v] = true;
            }
    }
    std::vector<int> gaps;
    for (int n = first; n <= limit; ++n)
        if (!hit[n]) gaps.push_back(n);
    std::printf("Equal centers: %zu missing, largest %d\n",
                gaps.size(), gaps.empty() ? 0 : gaps.back());
    // For each gap keep two centers fixed and shift the third by 1/2.
    for (int a = 0; a <= maxPair && !gaps.empty(); ++a) {
        const auto p = pairs(a);
        if (2 * p.back() > gaps.back()) break;
        std::vector<int> sums;
        for (int x : p)
            for (int y : p) sums.push_back(x + y);
        std::sort(sums.begin(), sums.end());
        for (int c : {a-1, a+1}) {
            if (c < 0 || gaps.empty()) continue;
            const auto shifted = pairs(c);
            auto found = [&](int n) {
                for (int z : shifted)
                    for (int v : singles) {
                        if (v + z + sums.front() > n) break;
                        if (std::binary_search(sums.begin(), sums.end(), n-z-v))
                            return true;
                    }
                return false;
            };
            gaps.erase(std::remove_if(gaps.begin(), gaps.end(), found), gaps.end());
        }
    }
    std::printf("Allowing one shift: %zu missing in [%d, %d]\n", gaps.size(), first, limit);
    return gaps.empty() ? 0 : 1;
}
