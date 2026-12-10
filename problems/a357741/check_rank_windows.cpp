#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::int64_t;

Integer semiprime_count(Integer limit) {
    if (limit < 4) return 0;
    Integer root = std::sqrt(static_cast<long double>(limit));
    while (root + 1 <= limit / (root + 1)) ++root;
    while (root > limit / root) --root;
    // The distinct floor quotients are closed under further division.
    std::vector<Integer> values;
    for (Integer first = 1; first <= limit;) {
        const auto v = limit / first;
        values.push_back(v);
        first = limit / v + 1;
    }
    const auto index = [&](Integer v) {
        return v <= root ? values.size() - v : limit / v - 1;
    };
    // Count integers >= 2 before sieving. At prime p remove composites
    // with smallest prime factor p, retaining p itself.
    std::vector<Integer> counts;
    counts.reserve(values.size());
    for (const auto v : values) counts.push_back(v - 1);
    std::vector<Integer> primes;
    for (Integer p = 2; p <= root; ++p) {
        const auto smaller = counts[index(p - 1)];
        if (counts[index(p)] == smaller) continue;
        primes.push_back(p);
        for (std::size_t i = 0; i < values.size() && values[i] >= p*p; ++i) {
            counts[i] -= counts[index(values[i] / p)] - smaller;
        }
    }
    // For each smaller prime p, count primes q in [p, limit / p].
    Integer result = 0;
    for (std::size_t i = 0; i < primes.size(); ++i) {
        result += counts[index(limit / primes[i])] - static_cast<Integer>(i);
    }
    return result;
}


void verify_seven_window() {
    constexpr Integer lo = 44666835097;
    constexpr Integer hi = 44714948774;
    std::vector<bool> composite(static_cast<Integer>(std::sqrt(hi)) + 2);
    std::vector<Integer> primes;
    for (Integer p = 2; p*p <= hi; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (auto multiple = p*p; multiple < static_cast<Integer>(composite.size()); multiple += p) {
            composite[multiple] = true;
        }
    }
    const auto rankLo = semiprime_count(lo);
    const auto rankHi = semiprime_count(hi);
    assert(5 * rankHi < lo && hi < 11 * rankLo);
    auto rank = semiprime_count(lo - 1);
    constexpr Integer width = 1 << 20;
    std::vector<Integer> matches;
    for (auto start = lo; start <= hi; start += width) {
        const auto end = std::min(start + width - 1, hi);
        std::vector<Integer> remaining(end - start + 1);
        std::vector<unsigned char> factors(remaining.size());
        for (Integer x = start; x <= end; ++x) remaining[x-start] = x;
        // Each unremoved factor after trial division is prime. An
        // entry with more than two factors can be ignored thereafter.
        for (const auto p : primes) {
            if (p*p > end) break;
            for (auto x = (start + p - 1) / p * p; x <= end; x += p) {
                auto i = x-start;
                if (factors[i] > 2) continue;
                do {
                    ++factors[i];
                    remaining[i] /= p;
                } while (remaining[i] % p == 0);
            }
        }
        for (auto x = start; x <= end; ++x) {
            auto i = x-start;
            if (factors[i] + (remaining[i] > 1) != 2) continue;
            ++rank;
            if (x == 7 * rank) {
                matches.push_back(x);
                std::cout << x << " has rank " << rank << '\n';
            }
        }
    }
    assert(rank == rankHi);
    const std::vector<Integer> expected{44690978227, 44690978647, 44690978983, 44690979529};
    assert(matches == expected);
    std::cout << "Window endpoint ranks: " << rankLo << ", " << rankHi << '\n';
}

void verify_lower_bound() {
    constexpr Integer last = 999999999999;
    Integer minimum_slack = last;
    int intervals = 0;
    for (Integer lo = 44714948774; lo <= last;) {
        const auto hi = std::min(last, 5 * lo / 4);
        const auto slack = 11 * semiprime_count(lo) - hi - hi / 128;
        assert(slack > 0);
        minimum_slack = std::min(minimum_slack, slack);
        ++intervals;
        lo = hi + 1;
    }
    std::cout << "Lower bound verified over " << intervals
              << " intervals, minimum slack " << minimum_slack << '\n';
}

int main() {
    verify_seven_window();
    verify_lower_bound();
    return 0;
}
