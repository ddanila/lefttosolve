#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>

int main() {
    constexpr int limit = 155724;
    std::vector<int> terms{1, 0, 1};
    std::vector<std::int64_t> prefix{0, 1, 1, 2};
    std::unordered_set<std::int64_t> ends{0, 1};
    int greatest_offset = 0;
    std::int64_t probes = 0;
    while (terms.size() < limit) {
        const auto last = terms.size() - 1;
        const int target = terms.back();
        int offset = 0;
        for (auto j = last; j-- > 0;) {
            ++probes;
            const auto wanted = prefix[j] + target;
            if (wanted <= prefix[last] && ends.contains(wanted)) {
                offset = last - j;
                break;
            }
        }
        assert(offset > 0);
        greatest_offset = std::max(greatest_offset, offset);
        terms.push_back(offset);
        ends.insert(prefix.back());
        prefix.push_back(prefix.back() + offset);
    }
    for (int n = 868; n <= 13056; ++n) {
        assert(terms[n - 1] == terms[n + 142668 - 1]);
    }
    for (int n = 13057; n <= limit; ++n) {
        assert(terms[n - 1] <= 12188);
    }
    for (std::size_t n = 0; n < terms.size(); ++n) {
        std::cout << n + 1 << ' ' << terms[n] << '\n';
    }
    std::cerr << "greatest offset " << greatest_offset << ", probes " << probes
              << ", sum " << prefix.back() << '\n';
}
