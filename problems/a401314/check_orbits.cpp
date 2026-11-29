#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using State = std::uint64_t;

State step(State y) {
    if (y % 2 == 1) {
        return 6 * y + 4;
    }
    return y % 4 == 0 ? 3 * y + 2 : (y - 2) / 4;
}

State jump(State y) {
    if (y == 0) {
        return 2;
    }
    if (y % 2 == 1) {
        return (3 * y + 1) / 2;
    }
    return y % 4 == 0 ? 3 * (y / 4) : (y - 2) / 4;
}

int main() {
    constexpr State limit = 100'000'000;
    constexpr State cutoff = 2 * limit;
    for (State y = 0; y < 10'000; ++y) {
        const State next = step(y);
        const State expected = y == 0 || y % 4 == 2 ? next : step(next);
        if (jump(y) != expected || (y != 0 && y % 4 != 2 && next == 2)) {
            std::cerr << "Shortcut mismatch at " << y << '\n';
            return 1;
        }
    }

    std::vector<bool> certified(cutoff + 1);
    certified[2] = true;
    std::vector<State> path;
    path.reserve(1024);
    State peak = 2;
    for (State n = 0; n <= limit; ++n) {
        State y = 2 * n;
        path.clear();
        while (y > cutoff || !certified[y]) {
            if (path.size() == 10000 || y > (std::numeric_limits<State>::max() - 1) / 3) {
                std::cerr << "Orbit exceeded its resource bound at seed " << n << '\n';
                return 1;
            }
            path.push_back(y);
            peak = std::max(peak, y);
            y = jump(y);
        }
        for (const State z : path) {
            if (z <= cutoff) {
                certified[z] = true;
            }
        }
    }
    std::cout << "Verified integer seeds 0 through " << limit << '\n'
              << "Largest compressed state reached: " << peak << '\n';
}
