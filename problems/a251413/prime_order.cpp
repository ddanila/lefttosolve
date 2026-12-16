// One-based indices as in OEIS. Optional stdin supplies an index/value table.
#include "../greedy_multiples.hpp"
#include <iostream>

static void check(bool ok, int n) {
    if (!ok) throw std::runtime_error("Failed at term " + std::to_string(n));
}

int main() {
    constexpr int length = 10000000;
    greedy_multiples::Candidates<180000000, true> pool;
    int a = 3, b = 5, previous = 5, prime = 5;
    int expected[2] = {}, counts[8] = {};
    int idx, value, rows = 0;
    for (int n = 1; n <= length; ++n) {
        const int x = n <= 3 ? 2*n-1 : pool.take(a,b,n <= 5000);
        if (std::cin >> idx >> value) {
            check(idx == n && value == x, n);
            ++rows;
        } else check(std::cin.eof(), n);
        if (n <= 3) continue;
        if (expected[n%2]) check(x == expected[n%2], n);
        expected[n%2] = 0;
        const int p = pool.largest_factor(x);
        if (x == p) {
            check(previous < p, n);
            previous = p;
        }
        if (p > prime) {
            // Check every intervening odd integer so p is the very next prime.
            for (int k = prime+2; k < p; k += 2)
                check(pool.largest_factor(k) != k, n);
            const int q = x/p;
            check((q == 3 || q == 5 || q == 7) && a%q == 0, n);
            ++counts[q];
            // All odd multiples of q below p have already occurred.
            // A monotone cursor for each q keeps this test linear.
            static int unseen[8] = {0,0,0,3,0,5,0,7};
            while (unseen[q] < p && pool.contains(unseen[q])) unseen[q] += 2*q;
            check(unseen[q] >= p, n);
            expected[n%2] = p;
            prime = p;
        }
        a = b;
        b = x;
    }
    check(prime == previous && !expected[0] && !expected[1], length);
    std::cout << "Matched input rows: " << rows << "\nLast prime: " << prime << '\n';
    for (int q : {3,5,7}) std::cout << q << "p: " << counts[q] << '\n';
}
