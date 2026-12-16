// A351497. Independent jump and full greedy replays. Indices start at 1.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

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

// For each prime p of s, search multiples of p below the best candidate.
// A cursor (p,d) certifies that every earlier positive multiple of p is
// used or shares a factor with d. Only consult it for d dividing m.
class Candidates {
    std::vector<int> factor, first;
    std::vector<bool> used;
    std::unordered_map<std::int64_t,int> cursor;

    static std::int64_t key(int p, int d) {
        return std::int64_t(d) * limit + p;
    }

    int improve(int p, int m, int best) {
        int &start = first[p];
        while (start < limit && used[start]) start += p;
        int d = 1, y = start;
        while (y < best) {
            if (used[y]) {
                y += p;
                continue;
            }
            int g = std::gcd(y, m);
            if (g == 1) {
                best = y;
                break;
            }
            // Enlarging d preserves the certificate. Its lcm divides m.
            if (d % g != 0) {
                if (d > 1) cursor[key(p,d)] = y;
                d = std::lcm(d, g);
                y = std::max(y, cursor[key(p,d)]);
            } else {
                y += p;
            }
        }
        if (d > 1) cursor[key(p,d)] = y;
        return best;
    }

public:
    Candidates() : factor(limit), first(limit), used(limit) {
        for (int p = 2; p < limit; ++p) {
            if (factor[p]) continue;
            first[p] = p;
            for (int y = p; y < limit; y += p) factor[y] = p;
        }
        used[1] = used[2] = used[3] = true;
    }

    int take(int s, int m, bool audit) {
        int x = limit;
        for (int u = s; u > 1;) {
            int p = factor[u];
            do { u /= p; } while (u % p == 0);
            x = improve(p, m, x);
        }
        check(x < limit && !used[x] && std::gcd(x,s) > 1 && std::gcd(x,m) == 1);
        if (audit) {
            for (int y = 1; y < x; ++y)
                check(used[y] || std::gcd(s,y) == 1 || std::gcd(m,y) > 1);
        }
        used[x] = true;
        return x;
    }
};

void replay() {
    Candidates pool;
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
