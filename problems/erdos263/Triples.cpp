// Enumerate the chronological triples whose quadratic ancestor tree has
// an integer path. Heights are a^2, b^2, c^2 after removing common scale.
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>

using I = std::int64_t;
static bool square(I n) {
    if (n < 0) return false;
    I t = std::sqrt(static_cast<double>(n));
    while (t*t > n) --t;
    while ((t+1)*(t+1) <= n) ++t;
    return t*t == n;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const int limit = std::stoi(argv[1]);
    if (limit < 1 || limit > 1000) return 2;
    std::ios::sync_with_stdio(false);
    for (I a = 1; a <= limit; ++a) {
        for (I b = 1; b <= limit; ++b) {
            I base = b*b*b*b, step = 4*(a*a+b*b)*b;
            for (I c = 1; c <= limit; ++c) {
                if (a == b && b == c) continue;
                if (square(base+step*c) || square(base-step*c))
                    std::cout << a << ' ' << b << ' ' << c << '\n';
            }
        }
    }
}
