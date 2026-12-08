// Exhaust the greedy recurrence and report which values have appeared.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <unordered_map>
#include <vector>

using Integer = std::uint64_t;

std::vector<Integer> prime_divisors(Integer value) {
    std::vector<Integer> primes;
    for (Integer p = 2; p <= value / p; ++p) {
        if (value % p != 0) continue;
        primes.push_back(p);
        do { value /= p; } while (value % p == 0);
    }
    if (value > 1) primes.push_back(value);
    return primes;
}

Integer strip_power(Integer value, Integer prime) {
    while (value % prime == 0) value /= prime;
    return value;
}

constexpr std::array<Integer, 6> small_primes{2, 3, 5, 7, 11, 13};
constexpr Integer wheel = 2 * 3 * 5 * 7 * 11 * 13;

unsigned small_mask(Integer value) {
    unsigned mask = 0;
    for (unsigned i = 0; i < small_primes.size(); ++i)
        if (value % small_primes[i] == 0) mask |= 1U << i;
    return mask;
}

Integer strip_small_primes(Integer value) {
    for (auto p : small_primes) value = strip_power(value, p);
    return value;
}

const auto masks = [] {
    std::array<unsigned char, wheel> result{};
    for (Integer i = 0; i < wheel; ++i) result[i] = small_mask(i);
    return result;
}();

class Greedy {
public:
    Greedy() : used(4, true) {}

    Integer next(Integer older, Integer previous) {
        Integer best = std::numeric_limits<Integer>::max();
        const auto combined_mask = small_mask(older) | small_mask(previous);
        const auto older_rest = strip_small_primes(older);
        const auto previous_rest = strip_small_primes(previous);
        for (auto p : prime_divisors(older)) {
            // After requiring p, exclude every other prime of the older value
            // and every prime of the previous value.
            const auto forbidden = combined_mask & ~masks[p % wheel];
            const auto older_other = p <= small_primes.back() ? older_rest : strip_power(older_rest, p);
            // A cursor can skip used values and permanently forbidden wheel
            // residues for its own mask. Large-prime exclusions vary by step.
            auto &first = p < small_cursors.size() ? small_cursors[p][forbidden]
                : first_unused.try_emplace(p, p).first->second;
            if (first == 0) first = p;
            const auto cursor_mask = p < small_cursors.size() ? forbidden : 0;
            while (taken(first) || (masks[first % wheel] & cursor_mask))
                first = advance(first, p);
            for (Integer candidate = first; candidate < best; candidate = advance(candidate, p)) {
                if (taken(candidate) || (masks[candidate % wheel] & forbidden)) continue;
                if (std::gcd(candidate, previous_rest) != 1 || std::gcd(candidate, older_other) != 1)
                    continue;
                best = candidate;
                break;
            }
        }
        if (best == std::numeric_limits<Integer>::max()) throw std::runtime_error("candidate overflow");
        if (best >= used.size()) {
            if (best >= used.max_size()) throw std::runtime_error("visited table overflow");
            used.resize(std::max(best + 1, 2 * static_cast<Integer>(used.size())));
        }
        used[best] = true;
        return best;
    }

    bool taken(Integer value) const {
        return value < used.size() && used[value];
    }

private:
    static Integer advance(Integer value, Integer step) {
        if (value > std::numeric_limits<Integer>::max() - step)
            throw std::runtime_error("candidate overflow");
        return value + step;
    }

    std::vector<bool> used;
    std::array<std::array<Integer, 1U << small_primes.size()>, 128> small_cursors{};
    std::unordered_map<Integer, Integer> first_unused;
};

int main(int argc, char **argv) {
    Integer count = 0;
    if (argc != 2) {
        std::cerr << "Usage: scan COUNT\n";
        return 2;
    }
    const std::string_view input = argv[1];
    const auto parsed = std::from_chars(input.data(), input.data() + input.size(), count);
    if (parsed.ec != std::errc{} || parsed.ptr != input.data() + input.size() || count < 3)
        return 2;

    Greedy greedy;
    Integer older = 2, previous = 3, largest = 3;
    for (Integer i = 3; i < count; ++i) {
        const auto value = greedy.next(older, previous);
        if (i < 3000) {
            // The test uses an independent rule for gcd being a prime power.
            for (Integer candidate = 1; candidate < value; ++candidate) {
                if (greedy.taken(candidate) || std::gcd(candidate, previous) != 1) continue;
                if (prime_divisors(std::gcd(candidate, older)).size() == 1)
                    throw std::logic_error("a smaller eligible candidate was skipped");
            }
        }
        older = previous;
        previous = value;
        largest = std::max(largest, value);
    }
    Integer first_missing = 1;
    while (greedy.taken(first_missing)) ++first_missing;
    Integer first_missing_mixed = first_missing;
    while (greedy.taken(first_missing_mixed) || prime_divisors(first_missing_mixed).size() < 3)
        ++first_missing_mixed;
    std::cout << "Terms: " << count << "; largest: " << largest
              << "; first missing: " << first_missing
              << "; first missing with at least three primes: " << first_missing_mixed << '\n';
}
