// Feed Robert Israel's A074636 b-file on stdin. All states up to the
// listed first hits fit comfortably in int64_t (|b| <= max(n,k)).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>

using I = std::int64_t;

int main() {
    I rows = 0, steps = 0, longest = 0, seed = 0, start = 0;
    for (std::string line; std::getline(std::cin, line); ) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream input(line);
        I n, stop;
        if (!(input >> n >> stop) || n != rows + 1 || stop < 2 || stop > 10000000)
            return 1;
        I x = n, run = 0, gap = 0, end = 0;
        for (I k = 1; k < stop; ++k) {
            assert(x != 0 && std::abs(x) <= std::max(n,k));
            // C++ truncates toward zero. Correct exactly the negative nonintegers.
            I y = x - k/x + (x < 0 && k%x != 0);
            if (k >= 576 && 2*x*x <= 3*k) {
                if (!end) {
                    end = k + 7;
                    for (I v = k; v >= 4; v /= 4) ++end;
                }
                assert(k < end);
                if (y == 0) assert(k+1 < end);
            } else {
                end = 0;
            }
            if (run) assert(2*gap <= std::abs(x+y));
            if (x*y < 0) {
                assert(x*x <= k);
                gap = std::abs(x+y);
                ++run;
                I first = k+1-run;
                if (run >= 4) {
                    I power = 1;
                    for (I j = 0; j < run-4; ++j) power *= 4;
                    assert(power <= k);
                }
                if (run > longest) {
                    longest = run;
                    seed = n;
                    start = first;
                }
            } else {
                if (y != 0) assert(x*x > k);
                run = 0;
            }
            x = y;
            ++steps;
        }
        assert(x == 0);
        if (++rows == 2000) break;
    }
    assert(rows == 2000);
    std::cout << rows << " first hits, " << steps << " transitions, longest run "
              << longest << " from seed " << seed << " at k=" << start << '\n';
}
