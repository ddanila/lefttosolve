#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

#ifdef NDEBUG
#error "Rank verification requires assertions"
#endif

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


void verify_monotone_cover(Integer first, const std::vector<Integer>& ranks,
                          const std::vector<Integer>& primes,
                          const std::vector<Integer>& expected, bool recount) {
    const Integer size = ranks.size();
    int above_count = 0, below_count = 0, equal_count = 0;
    const auto difference = [&](Integer i) { return ranks[i] - (first + i); };
    const auto check_rank = [&](Integer i) {
        if (recount) assert(semiprime_count(7 * (first + i)) == ranks[i]);
    };
    for (Integer start = 0; start < size;) {
        if (difference(start) == 0) {
            check_rank(start);
            const auto q = first + start;
            if (!std::binary_search(expected.begin(), expected.end(), 7 * q)) {
                assert(std::any_of(primes.begin(), primes.end(),
                                   [&](Integer p) { return p < q && q % p == 0; }));
            }
            ++equal_count;
            ++start;
            continue;
        }

        const bool above = difference(start) > 0;
        auto end = start;
        while (end + 1 < size && (above ? difference(end + 1) > 0
                                        : difference(end + 1) < 0)) {
            ++end;
        }
        // A left rank exceeding the right index excludes the entire
        // interval by monotonicity. The below case uses the right rank.
        if (above) {
            for (auto i = start; i <= end;) {
                check_rank(i);
                ++above_count;
                i = std::min(end + 1, ranks[i] - first);
            }
        } else {
            for (auto i = end; i >= start;) {
                check_rank(i);
                ++below_count;
                i = std::max(start - 1, ranks[i] - first);
            }
        }
        start = end + 1;
    }
    std::cout << "Monotone cover: " << above_count << " above, " << below_count
              << " below, " << equal_count << " equal singletons\n";
}

void verify_seven_window(bool recount) {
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
    const Integer first = (lo + 6) / 7;
    std::vector<Integer> ranks;
    ranks.reserve(hi / 7 - first + 1);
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
            const bool semiprime = factors[i] + (remaining[i] > 1) == 2;
            if (semiprime) ++rank;
            if (x % 7 == 0) ranks.push_back(rank);
            if (semiprime && x == 7 * rank) {
                matches.push_back(x);
                std::cout << x << " has rank " << rank << '\n';
            }
        }
    }
    assert(rank == rankHi);
    const std::vector<Integer> expected{44690978227, 44690978647, 44690978983, 44690979529};
    assert(matches == expected);
    assert(static_cast<Integer>(ranks.size()) == hi / 7 - first + 1);
    verify_monotone_cover(first, ranks, primes, expected, recount);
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

// Brown's published list in OEIS A357741 through the catalogue step's cutoff.
// Pure integer checks. The floating-point square root in semiprime_count is
// used solely as an initial guess and then corrected by integer division.
void verify_prefix() {
    constexpr int limit = 10000000;
    std::vector<unsigned char> omega(limit + 1);
    for (int p = 2; p <= limit; ++p) {
        if (omega[p]) continue;
        for (Integer power = p; power <= limit; power *= p) {
            for (Integer x = power; x <= limit; x += power) ++omega[x];
        }
    }
    const std::vector<Integer> expected{4, 6, 9, 21, 33, 129, 159, 3066835, 3067195,
                                        3067255, 3067615, 3067745, 3068045};
    std::vector<Integer> matches;
    Integer rank = 0;
    for (int x = 1; x <= limit; ++x) {
        if (omega[x] == 2) {
            ++rank;
            if (x % rank == 0) {
                matches.push_back(x);
                std::cout << x << " has rank " << rank << '\n';
            }
        }
        if (x <= 5000 || x % 10000 == 0 || (omega[x] == 2 && x % rank == 0))
            assert(semiprime_count(x) == rank);
    }
    assert(matches == expected);
    std::cout << "Prefix rank at " << limit << ": " << rank << std::endl;
}

void verify_side(bool left, bool verbose) {
    constexpr Integer cutoff = 1000000000000;
    const Integer end = left ? 44666835097 : 44714948774;
    const Integer low = left ? 5 : 7, high = left ? 7 : 11;
    Integer x = left ? 10000000 : cutoff;
    Integer r = semiprime_count(x);
    Integer slack1 = cutoff, slack2 = cutoff;
    int cells = 0;
    while (x != end) {
        // On the left run forward using the lower endpoint's rank.
        // On the right run backward using the upper endpoint's rank.
        Integer y = left ? std::min({end, 7*r - 1, x + x/32})
                         : std::max({end, 7*r + 1, x - x/16});
        assert(left ? x < y : x > y);
        Integer s = semiprime_count(y);
        const Integer a = left ? x : y, b = left ? y : x;
        const Integer ra = left ? r : s, rb = left ? s : r;
        assert(1 < ra && ra <= rb && low * rb < a && b < high * ra);
        if (verbose)
            std::cout << "cell " << low << ' ' << high << ' ' << a << ' ' << b
                      << ' ' << ra << ' ' << rb << '\n';
        slack1 = std::min(slack1, a - low * rb);
        slack2 = std::min(slack2, high * ra - b);
        ++cells;
        x = y;
        r = s;
    }
    std::cout << "Between " << low << " and " << high << ": " << cells
              << " intervals, minimum slacks " << slack1 << ", " << slack2
              << ", final endpoint " << x << " rank " << r << std::endl;
}


int main(int argc, char** argv) {
    if ((argc == 2 || (argc == 3 && std::string_view(argv[2]) == "--cells")) &&
        std::string_view(argv[1]) == "--through-trillion") {
        verify_prefix();
        verify_side(true, argc == 3);
        verify_seven_window(false);
        verify_side(false, argc == 3);
        return 0;
    }
    const bool recount = argc == 2 && std::string_view(argv[1]) == "--recount-checkpoints";
    if (argc != 1 && !recount) {
        std::cerr << "Usage: check-rank-windows [--recount-checkpoints | --through-trillion [--cells]]\n";
        return 2;
    }
    verify_seven_window(recount);
    verify_lower_bound();
    return 0;
}
