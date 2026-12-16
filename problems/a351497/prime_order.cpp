// A351497. Independent jump and full greedy replays. Indices start at 1.
#include <algorithm>
#include "../greedy_multiples.hpp"
#include <iostream>
#include <numeric>
#include <stdexcept>

namespace {
constexpr int small = 2376851, big = 2376859;
constexpr int limit = 10000000;
void check(bool ok) {
    if (!ok) throw std::runtime_error("A351497 verification failed");
}

bool prime(int n) {
    for (int d = 2; d <= n / d; ++d)
        if (n % d == 0) return false;
    return n >= 2;
}

// No sieve, history, or cursor cache. Until the first jump past s, the
// leaders are fixed. Every eligible unused prime dividing s is taken first.
void jumps() {
    int s = 2, m = 3;
    int first_big = -1;
    for (int j = 0; j < limit; ++j) {
        if (s % big == 0 && first_big < 0) {
            first_big = j;
            std::cout << "First lower leader divisible by " << big << ": "
                      << j << " (" << s << ", " << m << ")\n";
        }
        if (s % small == 0) {
            std::cout << "First lower leader divisible by " << small << ": "
                      << j << " (" << s << ", " << m << ")\n";
            check(first_big == 2181785 && j == 4363562);
            return;
        }
        int x = s + 1;
        while (x < limit && (std::gcd(s, x) == 1 || std::gcd(m, x) != 1)) ++x;
        check(x < limit);
        s = std::min(x, m);
        m = std::max(x, m);
    }
    throw std::runtime_error("Jump search exhausted");
}

void replay() {
    greedy_multiples::Candidates<limit, false> pool;
    int s = 2, m = 3;
    bool saw_big = false;
    for (int i = 4; i < limit; ++i) {
        int x = pool.take(s, m, i <= 5000);
        if (i == 176478) check(x == 42);
        if (i == 4594538) check(x == big);
        if (i == 9193406) check(x == small);
        if (x == small || x == big || x == 42)
            std::cout << "a(" << i << ") = " << x << " with leaders "
                      << s << ", " << m << '\n';
        if (x == big) {
            check(i == 4594538 && s == 4753718 && m == 4753735);
            saw_big = true;
        }
        if (x == small) {
            check(saw_big && i == 9193406 && s == 9507404 && m == 9507411);
            return;
        }
        if (x > s) {
            s = std::min(m, x);
            m = std::max(m, x);
        }
    }
    throw std::runtime_error("Full replay exhausted");
}
} // namespace

int main() {
    check(prime(small) && prime(big) && small < big);
    jumps();
    replay();
}
