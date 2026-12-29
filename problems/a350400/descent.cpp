// Check the A350399 count at each k in [lower, limit] with the given stride.
// Use "product" for the Lean formula and "square" for a second implementation.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>

using Mask = std::vector<std::uint8_t>;

Mask eratosthenes(int top) {
    Mask prime(top + 1, 1);
    prime[0] = prime[1] = 0;
    for (int p = 2; p * p <= top; ++p)
        if (prime[p])
            for (int j = p * p; j <= top; j += p)
                prime[j] = 0;
    return prime;
}

// Mark each composite once using its smallest prime factor.
Mask euler(int top) {
    Mask prime(top + 1, 1);
    prime[0] = prime[1] = 0;
    std::vector<int> seen;
    for (int n = 2; n <= top; ++n) {
        if (prime[n]) seen.push_back(n);
        for (int p : seen) {
            if (p > top / n) break;
            prime[p * n] = 0;
            if (n % p == 0) break;
        }
    }
    return prime;
}

int by_product(int k, const Mask &prime, const std::vector<int> &primes) {
    int count = 0;
    for (int p : primes) {
        if (p > k) break;
        const int q = 2 * k - p;
        if (prime[q])
            count += prime[(std::uint64_t(p) * q) % (2 * k)];
    }
    return count;
}

// Enumerate the larger prime q instead. Now pq is congruent to -q^2.
int by_square(int k, const Mask &prime, const std::vector<int> &primes) {
    int count = 0;
    for (auto it = std::lower_bound(primes.begin(), primes.end(), k);
         it != primes.end() && *it < 2 * k; ++it) {
        const int q = *it;
        if (!prime[2 * k - q]) continue;
        const int r = (std::uint64_t(q) * q) % (2 * k);
        if (r != 0 && prime[2 * k - r]) ++count;
    }
    return count;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    const bool second = std::strcmp(argv[1], "square") == 0;
    if (!second && std::strcmp(argv[1], "product") != 0) return 2;
    auto read = [](const char *str) {
        const auto end = str + std::strlen(str);
        int x = 0;
        const auto result = std::from_chars(str, end, x);
        return (result.ec == std::errc{} && result.ptr == end && x >= 1 && x <= 10000000)
            ? x : -1;
    };
    const int lower = read(argv[2]), limit = read(argv[3]), stride = read(argv[4]);
    if (lower <= 0 || lower > limit || stride <= 0) return 2;
    const Mask prime = second ? euler(2 * limit) : eratosthenes(2 * limit);
    std::vector<int> primes, counts(limit + 1);
    for (int p = 2; p <= (second ? 2 * limit : limit); ++p)
        if (prime[p]) primes.push_back(p);
    #pragma omp parallel for schedule(dynamic, 64) num_threads(4)
    for (int k = lower; k <= limit; k += stride)
        counts[k] = second ? by_square(k, prime, primes) : by_product(k, prime, primes);
    for (int k = lower; k <= limit; k += stride)
        if (std::printf("%d %d\n", k, counts[k]) < 0) return 1;
    return std::fflush(stdout) != 0;
}
