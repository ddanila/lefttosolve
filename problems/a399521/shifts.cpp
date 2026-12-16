// Verify proposed periods and search for translated square witnesses.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Row = std::vector<uint8_t>;
std::vector<int> primes(int x) {
    std::vector<int> out;
    for (int p = 2; p <= x; ++p) if (x % p == 0) {
        out.push_back(p);
        while (x % p == 0) x /= p;
    }
    return out;
}

int main() {
    constexpr int width = 12000000;
    std::vector<Row> grid;
    int start = 0, M = 1, previous = 1;
    for (int y = 0; y <= 130; ++y) {
        int index, period;
        if (!(std::cin >> index >> period) || index != y || period <= 0 ||
            period > width) return 2;
        long long full = std::lcm<long long>(M,period);
        if (full * 2 + y + start > width) return 3;
        const int L = full;
        grid.emplace_back(width);
        auto &row = grid.back();
        int run = 0, end = 0;
        for (int x = 0; x < width; ++x) {
            uint64_t blocked = 0;
            for (int d = 1; d <= std::min(x,y); ++d) {
                auto c = row[x-d];
                if (grid[y-d][x] == c && grid[y-d][x-d] == c)
                    blocked |= uint64_t(1) << c;
            }
            if (~blocked == 0) throw std::runtime_error("color overflow");
            row[x] = __builtin_ctzll(~blocked);
            if (x >= start+L) {
                run = row[x] == row[x-L] ? run+1 : 0;
                if (run >= y) {
                    start = x+1-y-L;
                    end = x+1;
                    break;
                }
            }
        }
        if (!end || start+2*L+y > width) throw std::runtime_error("increase width");
        for (int x = end; x < width; ++x) row[x] = row[x-L];
        auto repeats = [&](int shift) {
            return std::equal(row.begin()+start, row.begin()+start+L, row.begin()+start+shift);
        };
        if (!repeats(period)) return 4;
        for (int p : primes(period)) if (repeats(period/p)) return 5;
        if (y >= 64) for (int p : primes(previous)) {
            int shift = M/p;
            bool found = false;
            for (int x = start+y; x < start+y+L && !found; ++x)
                for (int d = 1; d <= y; ++d) {
                    auto c = row[x];
                    if (row[x-d] == c && grid[y-d][x+shift] == c &&
                        grid[y-d][x+shift-d] == c) {
                        std::cout << y-1 << ' ' << p << ' ' << x << ' ' << d << ' ' << int(c) << '\n';
                        found = true;
                        break;
                    }
                }
            if (!found) std::cout << y-1 << ' ' << p << " missing\n";
        }
        previous = period;
        M = L;
    }
    std::cerr << "verified through row 130\n";
}
