#include <algorithm>
#include <cstdint>
#include <exception>
#include <iostream>
#include <string>
#include <vector>

using Integer = std::int64_t;

static std::vector<bool> prime_sieve(int limit) {
    std::vector<bool> prime(limit + 1, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p <= limit / p; ++p) {
        if (prime[p]) {
            for (int i = p * p; i <= limit; i += p) {
                prime[i] = false;
            }
        }
    }
    return prime;
}

static bool margin(Integer n, Integer x, Integer q) {
    const Integer deleted = x - n;
    return 2 * q * n >= q * q + 2 * deleted * deleted + 4 * q * deleted + 2 * x;
}

static int cutoff(int n, int x) {
    if (!margin(n, x, n)) {
        return n + 1;
    }
    int low = 1;
    int high = n;
    while (low < high) {
        const int mid = low + (high - low) / 2;
        if (margin(n, x, mid)) {
            high = mid;
        } else {
            low = mid + 1;
        }
    }
    return low;
}

int main(int argc, char **argv) {
    Integer limit = 1'000'000;
    if (argc == 2) {
        try {
            std::size_t parsed = 0;
            limit = std::stoll(argv[1], &parsed);
            if (argv[1][parsed] != '\0') {
                limit = 0;
            }
        } catch (const std::exception &) {
            limit = 0;
        }
    }
    if (argc > 2 || limit < 1 || limit > 2'000'000) {
        std::cerr << "usage: check_pair_counts [prefix length from 1 through 2000000]\n";
        return 2;
    }

    // The even numbers 4 through 2*limit+2 already supply limit composites.
    const auto prime = prime_sieve(2 * limit + 2);
    std::vector<int> composites(1, 0);
    std::vector<int> cutoffs(1, 0);
    int max_cutoff = 0;
    for (int x = 4; static_cast<Integer>(composites.size()) <= limit; ++x) {
        if (!prime[x]) {
            const int n = static_cast<int>(composites.size());
            const int c = cutoff(n, x);
            composites.push_back(x);
            cutoffs.push_back(c);
            max_cutoff = std::max(max_cutoff, c);
        }
    }

    // A reverse scan gives the last n requiring an explicit check for each q.
    std::vector<int> last_needed(max_cutoff, 0);
    int covered = 0;
    for (int n = static_cast<int>(limit); n >= 1; --n) {
        while (covered + 1 < cutoffs[n]) {
            last_needed[++covered] = n;
        }
    }

    Integer explicit_checks = 0;
    for (int p = 3; p < max_cutoff; p += 2) {
        if (!prime[p]) {
            continue;
        }
        for (Integer power = p; power < max_cutoff; power *= p) {
            const int q = static_cast<int>(power);
            std::vector<int> counts(q, 0);
            Integer opposite_pairs = 0;
            Integer equal_indices = 0;
            for (int n = 1; n <= last_needed[q]; ++n) {
                const int residue = composites[n] % q;
                const int opposite = residue == 0 ? 0 : q - residue;
                opposite_pairs += counts[opposite];
                ++counts[residue];
                equal_indices += (n - 1) / q;
                if (q < n && q < cutoffs[n]) {
                    ++explicit_checks;
                    if (opposite_pairs < equal_indices) {
                        std::cerr << "failure at n=" << n << ", q=" << q << ": "
                                  << opposite_pairs << " < " << equal_indices << '\n';
                        return 1;
                    }
                }
            }
        }
    }
    std::cout << "verified through n=" << limit << ", largest composite=" << composites.back()
              << ", maximum cutoff=" << max_cutoff << ", explicit checks=" << explicit_checks << '\n';
}
