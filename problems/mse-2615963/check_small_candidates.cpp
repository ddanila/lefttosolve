#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::int64_t;

bool local_condition(Integer n, Integer p) {
    const bool positive = (n - 1) % (p - 1) == 0;
    const bool negative = (n - 1) % (p + 1) == 0;
    return positive != negative && (n / p) % p == (positive ? 1 : p - 1);
}

int main() {
    constexpr Integer limit = 1'000'000'000'000;
    std::vector<Integer> primes;
    Integer inspected = 0;
    Integer solutions = 0;
    // The signed reciprocal restrictions leave only n = 1 mod 12 in
    // this range, with at least five distinct prime factors.
    for (Integer p = 3; p * (p * (p - 1) + 1) <= limit; p += 2) {
        bool prime = true;
        for (Integer q : primes) {
            if (q * q > p) break;
            if (p % q == 0) {
                prime = false;
                break;
            }
        }
        if (!prime) continue;
        primes.push_back(p);
        if (p < 17) continue;

        for (Integer sign : {1, -1}) {
            const Integer stride = p * (p - sign);
            for (Integer offset = 1; offset <= 12; ++offset) {
                const Integer first = stride * offset + sign;
                if ((p % 12) * (first % 12) % 12 != 1) continue;
                for (Integer m = first; p * m <= limit; m += 12 * stride) {
                    ++inspected;
                    const Integer n = p * m;
                    if (!local_condition(n, p)) continue;

                    Integer remaining = m;
                    int factors = 1;
                    bool valid = true;
                    for (Integer q : primes) {
                        if (q >= p || remaining == 1) break;
                        if (remaining % q != 0) continue;
                        remaining /= q;
                        if (remaining % q == 0 || !local_condition(n, q)) {
                            valid = false;
                            break;
                        }
                        ++factors;
                    }
                    if (valid && remaining == 1 && factors >= 5) {
                        ++solutions;
                        std::cout << "candidate " << n << '\n';
                    }
                }
            }
        }
    }
    assert(inspected == 545'120'071);
    std::cout << "Bound " << limit << ", progressions visited " << inspected
              << ", simultaneous solutions " << solutions << '\n';
    return solutions != 0;
}
