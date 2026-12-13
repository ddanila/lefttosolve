// Merge increasing streams of sums, one stream per interval length.
// GCC/Clang, 128-bit unsigned arithmetic. No probabilistic equality tests.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using U = unsigned __int128;
using Index = std::uint32_t;
struct Run { U sum; Index start, length; };

static std::string decimal(U x) {
    return x < 10 ? std::to_string(unsigned(x)) :
                    decimal(x / 10) + char('0' + x % 10);
}

static U power(Index x, unsigned n, U bound) {
    U p = 1;
    while (n--) {
        if (p > bound / x) return bound + 1;
        p *= x;
    }
    return p;
}

static U scan(unsigned n, U bound, bool report) {
    std::vector<U> prefix{0};
    for (Index x = 1; ; ++x) {
        U p = power(x, n, bound);
        if (p > bound) break;
        // For n >= 5 and bound <= 10^27 there are < 252000 terms.
        if (x > 252000) std::abort();
        prefix.push_back(prefix.back() + p);
    }
    std::vector<Run> heap;
    for (Index l = 2; l < prefix.size() && prefix[l] <= bound; ++l)
        heap.push_back({prefix[l], 1, l});
    Run prev{0, 0, 0};
    std::uint64_t count = 0;
    while (!heap.empty()) {
        Run r = heap.front();
        if (r.sum < prev.sum) std::abort();
        if (prev.sum == r.sum) {
            if (report)
                std::cout << "collision n=" << n << " N=" << decimal(r.sum)
                          << " starts " << prev.start << " and " << r.start
                          << " lengths " << prev.length << " and " << r.length << '\n';
            return r.sum;
        }
        prev = r;
        ++count;
        ++r.start;
        const Index end = r.start + r.length - 1;
        if (end >= prefix.size() || (r.sum = prefix[end] - prefix[r.start-1]) > bound) {
            r = heap.back();
            heap.pop_back();
            if (heap.empty()) break;
        }
        // Only the root was changed. Restore the minimum heap.
        std::size_t i = 0;
        while (2*i+1 < heap.size()) {
            std::size_t j = 2*i+1;
            if (j+1 < heap.size() && heap[j+1].sum < heap[j].sum) ++j;
            if (r.sum <= heap[j].sum) break;
            heap[i] = heap[j];
            i = j;
        }
        heap[i] = r;
    }
    // Independent count by right endpoint, with a monotone left endpoint.
    std::uint64_t expected = 0;
    for (Index b = 2, a = 1; b < prefix.size(); ++b) {
        while (prefix[b] - prefix[a-1] > bound) ++a;
        expected += b-a;
    }
    if (expected != count) std::abort();
    if (report) std::cout << n << " " << count << std::endl;
    return 0;
}

int main() {
    if (scan(1, 9, false) != 9 || scan(2, 365, false) != 365 ||
        scan(3, 33075, false) != 33075 || scan(3, 33074, false) != 0) return 2;
    U limit = 1;
    for (int i = 0; i < 27; ++i) limit *= 10;
    for (unsigned n = 5; power(2, n, limit) < limit; ++n)
        if (scan(n, limit, true)) return 1;
}
