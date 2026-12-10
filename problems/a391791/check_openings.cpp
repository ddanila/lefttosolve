#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>

int main() {
    for (int n = 13; n <= 22; ++n) {
        const int mask_count = 1 << n;
        const int total = n * (n + 1) / 2;
        std::vector<int> sums(mask_count), scales(mask_count, 1);
        std::vector<int> fixed_winner_offsets(mask_count);
        std::vector<std::vector<int>> states(mask_count);

        // Basket exchange makes the centered score an even function.
        auto score = [&](int mask, int difference) {
            difference = std::abs(difference);
            if (difference >= sums[mask])
                return scales[mask] * difference + fixed_winner_offsets[mask];
            return states[mask][difference / 2];
        };

        for (int mask = 1; mask < mask_count; ++mask) {
            const int least_bit = mask & -mask;
            const int least = __builtin_ctz(least_bit) + 1;
            const int greatest = 32 - __builtin_clz(static_cast<unsigned>(mask));
            const int without_least = mask ^ least_bit;
            const int without_greatest = mask ^ (1 << (greatest - 1));
            sums[mask] = sums[without_least] + least;
            scales[mask] = 2 * scales[without_least];

            // With a fixed winner, send the largest coin to it or the
            // smallest coin to the other basket. The two affine scores add.
            fixed_winner_offsets[mask] = fixed_winner_offsets[without_least]
                + fixed_winner_offsets[without_greatest]
                + scales[without_least] * (greatest - least);

            const int assigned = total - sums[mask];
            const int stop = std::min(assigned, sums[mask] - 1);
            states[mask].resize((stop + 2) / 2);
            for (int difference = assigned % 2; difference <= stop; difference += 2) {
                int plus = 0, minus = 0;
                for (int rest = mask; rest; rest &= rest - 1) {
                    const int bit = rest & -rest;
                    const int coin = __builtin_ctz(bit) + 1;
                    plus = std::max(plus, score(mask ^ bit, difference + coin));
                    minus = std::max(minus, score(mask ^ bit, difference - coin));
                }
                states[mask][difference / 2] = plus + minus;
            }
        }

        const int expected = (n + 3) / 2;
        const int full = mask_count - 1;
        const int expected_score = score(full ^ (1 << (expected - 1)), expected);
        int ties = 0;
        for (int coin = 1; coin <= n; ++coin) {
            const int candidate_score = score(full ^ (1 << (coin - 1)), coin);
            if (candidate_score > expected_score) {
                std::cerr << "Counterexample: n=" << n << ", coin=" << coin
                          << ", scores " << candidate_score << " > " << expected_score << '\n';
                return 1;
            }
            if (candidate_score == expected_score) ++ties;
        }
        std::cout << n << ' ' << expected << ' ' << expected_score << ' ' << ties << std::endl;
    }
}
