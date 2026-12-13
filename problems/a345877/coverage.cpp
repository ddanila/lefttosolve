// Two independent evaluations of the 100th hit, using 1-based times.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>

constexpr int H = 100;
constexpr int limit = 1098167;
using Row = std::array<int, H + 1>;

Row direct(int d) {
    Row count{}, last{};
    int remaining = H, x = 1;
    for (int n = 1; n <= d * limit && remaining; ++n) {
        if (x <= H && ++count[x] == H) {
            last[x] = n;
            --remaining;
        }
        x = x % d == 0 ? x / d : n + 1 - x;
    }
    assert(!remaining);
    return last;
}

Row blocks(int d) {
    Row count{}, last{};
    int remaining = H;
    auto record = [&](int start, int value, int steps) {
        for (int j = 0; j <= steps && value + j <= H; ++j) {
            if (++count[value + j] == H) {
                last[value + j] = start + 2 * j;
                --remaining;
            }
        }
    };
    for (int n = 1, x = 1; n <= d * limit && remaining;) {
        const int y = n + 1 - x;
        // The two subsequences increase by one until the first division.
        const int r = (d - x % d) % d, s = (d - y % d) % d;
        if (r <= s) {
            record(n, x, r);
            record(n + 1, y, r - 1);
            n += 2 * r + 1;
            x = (x + r) / d;
        } else {
            record(n, x, s);
            record(n + 1, y, s);
            n += 2 * s + 2;
            x = (y + s) / d;
        }
    }
    assert(!remaining);
    return last;
}

int main() {
    int peak = 0, worst = 0;
    for (int d = 2; d < 3 * (2 * H - 1); ++d) {
        const Row last = direct(d);
        if (last != blocks(d)) return 1;
        for (int m = 1; m <= H; ++m) {
            if (last[m] <= 0 || last[m] > limit * d) return 2;
            peak = std::max(peak, last[m]);
            worst = std::max(worst, (last[m] + d - 1) / d);
            if (last[m] > (limit - 1) * d)
                std::cout << "sharp d=" << d << " m=" << m << " n=" << last[m] << '\n';
        }
    }
    std::cout << "maximum index " << peak << ", least integral factor " << worst << '\n';
    return worst == limit && peak == 96381347 ? 0 : 3;
}
