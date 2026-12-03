#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

constexpr int limit = 2048;
static std::uint8_t colors[limit + 1][limit + 1];

int main() {
    std::array<std::array<bool,110>,2> fixed{};
    for (auto &row : fixed) row.fill(true);
    int positions = 0, highest_threshold = 6, witness = -1;
    for (int x = 0; x <= limit; ++x) {
        for (int y = 0; y <= x; ++y) {
            unsigned mask = 0;
            for (int d = 1; d <= y; ++d) {
                unsigned c = colors[x-d][y-d];
                if (colors[x][y-d] == c && colors[x-d][y] == c) mask |= 1U << c;
            }
            unsigned c = __builtin_ctz(~mask);
            assert(c < 31);
            colors[x][y] = colors[y][x] = c;
        }
        if (x >= 110 && (x % 32 == 29 || x % 32 == 30)) {
            ++positions;
            for (int y = 0; y < 110; ++y) {
                fixed[x%32-29][y] &= colors[x][y] == colors[y][y];
            }
            assert(colors[x][x] >= 7);
            unsigned matches = 0;
            for (int y = 0; y < x; ++y) {
                unsigned c = colors[y][y];
                if (colors[x][y] == c) matches |= 1U << c;
            }
            int k = 6;
            while (matches & (1U << (k + 1))) ++k;
            if (k > highest_threshold) {
                highest_threshold = k;
                witness = x;
            }
        }
        std::cout << x << ' ' << static_cast<int>(colors[x][x]) << '\n';
    }
    for (int r = 0; r < 2; ++r) {
        for (int c = 0; c < 7; ++c) {
            for (int y = 0; y < 110; ++y) {
                if (fixed[r][y] && colors[y][y] == c) {
                    std::cerr << 29+r << ' ' << c << ' ' << y << '\n';
                    break;
                }
            }
        }
    }
    auto eq = [&](int x, int w) {
        for (int y = 0; y <= 30; ++y) {
            if (colors[x][y] != colors[x + w][y]) return false;
        }
        return true;
    };
    for (int w = 1; w <= 512; ++w) {
        int start = limit - w;
        while (start >= 30 && eq(start, w)) --start;
        if (limit - w - start >= 30) {
            std::cerr << "strip period " << w << ", start " << start + 1 << '\n';
            break;
        }
    }
    std::cerr << "positions " << positions << ", highest k " << highest_threshold
              << ", first witness " << witness << '\n';
}
