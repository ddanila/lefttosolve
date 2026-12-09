// Numerical check for the eleven primes in Lonely Runner H2.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::array<std::uint64_t, 4>;
struct Choice {
    Mask bad{};
    bool even;
    int speed;
};

struct Sieve {
    std::vector<Choice> choices;
    std::vector<std::vector<int>> by_time;
    std::vector<int> order;
    std::uint64_t nodes = 0;
    std::vector<int> witness;

    bool cover(const Mask& left, int remaining, int even_budget) {
        ++nodes;
        int outstanding = 0;
        for (auto word : left) outstanding += std::popcount(word);
        if (!outstanding) return true;
        if (!remaining) return false;

        std::array<int, 4 * (79 - 1)> gain{};
        std::array<int, 6> best_odd{}, best_even{};
        for (int i = 0; i < (int)choices.size(); ++i) {
            const auto& choice = choices[i];
            if (choice.even && !even_budget) continue;
            for (int j = 0; j < 4; ++j) gain[i] += std::popcount(choice.bad[j] & left[j]);
            auto& best = choice.even ? best_even : best_odd;
            int value = gain[i];
            const int limit = choice.even ? even_budget : remaining;
            for (int j = 0; j < limit && value > best[limit - 1]; ++j)
                if (value > best[j]) std::swap(value, best[j]);
        }
        int odd = 0, even = 0, bound = 0, last = 0;
        for (int i = 0; i < remaining; ++i) {
            last = best_odd[odd] >= best_even[even] ? best_odd[odd++] : best_even[even++];
            bound += last;
        }
        if (bound < outstanding) return false;

        // The other masks can cover at most the sum of the largest remaining-1 gains.
        const int need = std::max(1, outstanding - (bound - last));
        int pivot = -1;
        int min_options = 321;
        int inspected = 0;
        for (const int time : order) {
            if (!(left[time / 64] >> (time % 64) & 1)) continue;
            int count = 0;
            for (int index : by_time[time]) count += gain[index] >= need;
            if (!count) return false;
            if (count < min_options) { pivot = time; min_options = count; }
            if (++inspected >= 16) break;
        }
        for (int index : by_time[pivot]) {
            if (gain[index] < need) continue;
            const auto& choice = choices[index];
            Mask next{};
            for (int j = 0; j < 4; ++j) next[j] = left[j] & ~choice.bad[j];
            if (cover(next, remaining - 1, std::min(even_budget - int(choice.even), remaining - 1))) {
                witness.push_back(choice.speed);
                return true;
            }
        }
        return false;
    }

    bool run(int prime) {
        const int modulus = 8 * prime;
        int anchor = 0;
        while (anchor % prime != 1) anchor += 8;
        auto good = [&](int speed, int time) {
            int residue = speed * time % modulus;
            return prime <= residue && residue <= 7 * prime;
        };
        std::vector<int> times;
        for (int time = 1; time <= modulus/2; ++time)
            if (good(anchor, time)) times.push_back(time);
        if (times.size() > 64 * Mask{}.size())
            throw std::logic_error("Too many anchor times for the mask");
        by_time.resize(times.size());
        for (int speed = 1; speed < modulus; ++speed) {
            if (! (1 <= speed % prime && speed % prime <= prime / 2) || speed == anchor) continue;
            Choice candidate{{}, speed % 2 == 0, speed};
            for (int i = 0; i < (int)times.size(); ++i)
                if (!good(speed, times[i])) candidate.bad[i / 64] |= std::uint64_t(1) << (i % 64);
            if (std::none_of(choices.begin(), choices.end(), [&](const Choice& c) {
                return c.bad == candidate.bad && c.even == candidate.even;
            })) choices.push_back(candidate);
        }
        Mask left{};
        for (int i = 0; i < (int)times.size(); ++i) {
            order.push_back(i);
            left[i / 64] |= std::uint64_t(1) << (i % 64);
            for (int j = 0; j < (int)choices.size(); ++j)
                if (choices[j].bad[i / 64] >> (i % 64) & 1) by_time[i].push_back(j);
        }
        std::sort(order.begin(), order.end(), [&](int a, int b) { return by_time[a].size() < by_time[b].size(); });
        // A common unit congruent to 1 mod prime can normalize one odd speed
        // to 1 mod 8 without moving the fixed even anchor.
        for (int speed = 1; speed < modulus; speed += 8) {
            if (!(1 <= speed % prime && speed % prime <= prime / 2)) continue;
            Mask next = left;
            for (int i = 0; i < (int)times.size(); ++i)
                if (!good(speed, times[i])) next[i / 64] &= ~(std::uint64_t(1) << (i % 64));
            if (cover(next, 5, 4)) {
                witness.push_back(speed);
                return true;
            }
        }
        return false;
    }
};

int main() {
    for (int prime : {31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79}) {
        Sieve sieve;
        bool possible = sieve.run(prime);
        std::cout << prime << ' ' << sieve.nodes << (possible ? " cover" : " no cover");
        for (const int speed : sieve.witness) std::cout << ' ' << speed;
        std::cout << std::endl;
    }
}
