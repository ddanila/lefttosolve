#include "../greedy_multiples.hpp"
#include <iostream>

int main() {
    greedy_multiples::Candidates<150000000, false, true> pool;
    int a = 2, b = 3, p = 59, hole = 2, due[2] = {}, count = 0;
    int index, value, rows = 0;
    double maxRatio = 0, minHole = 1e9;
    for (int n = 1; n <= 5000000; ++n) {
        const int x = n <= 3 ? n : pool.take(a, b, n <= 5000);
        if (std::cin >> index >> value) {
            if (index != n || value != x) return 2;
            ++rows;
        } else if (!std::cin.eof()) return 2;
        if (n == 3) std::cout << "pair 2\n";
        if (n <= 3) continue;
        int q = a;
        while (q != pool.largest_factor(q)) q /= pool.largest_factor(q);
        if (n >= 58) {
            if (q > 2 && 11LL*x >= 10LL*q*p) return 5;
            if (q > 2) maxRatio = std::max(maxRatio, double(x) / q / p);
            if (pool.largest_factor(x) >= p) {
                if (x != 2*p || q != 2) {
                    std::cout << "unexpected introduction " << n << ' ' << x << '\n';
                    return 1;
                }
                while (pool.contains(hole)) hole += 2;
                minHole = std::min(minHole, double(hole) / p);
                if (10LL*hole <= 13LL*p) {
                    std::cout << "early hole " << n << ' ' << hole << ' ' << p << '\n';
                    return 1;
                }
                if (due[n%2]) return 3;
                due[n%2] = p;
                do { p += 2; } while (pool.largest_factor(p) != p);
            } else if (due[n%2]) {
                if (due[n%2] != x) return 4;
                due[n%2] = 0;
                ++count;
            }
        }
        if (pool.largest_factor(x) == x && pool.largest_factor(b) == b)
            std::cout << "pair " << n-1 << '\n';
        a = b;
        b = x;
    }
    std::cout << rows << " matched rows, " << count << " completed introductions, next "
              << p << ", max ratio " << maxRatio << ", min hole ratio " << minHole << '\n';
}
