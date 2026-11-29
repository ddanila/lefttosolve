#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numbers>
#include <vector>

int main() {
    constexpr int walkers = 1'000'000;
    constexpr int half_width = 4096;
    constexpr int width = 2 * half_width + 1;
    constexpr int height = 4096;
    constexpr int dx[] = {0, 1, 0, -1};
    constexpr int dy[] = {-1, 0, 1, 0};
    const long double q_zero = 1 - 2 / std::numbers::pi_v<long double>;

    std::vector<std::uint8_t> rotors(width * height);
    std::vector<int> count(width);
    std::int64_t steps = 0;
    int balance = 0;
    int first_left_lead = 0;
    int left_lead_coordinate = 0;
    int min_exit = 0;
    int max_exit = 0;
    long double min_discrepancy = 0;
    long double max_discrepancy = 0;
    for (int n = 1; n <= walkers; ++n) {
        int x = 0;
        int y = 1;
        while (y != 0) {
            if (std::abs(x) > half_width || y > height) {
                std::cerr << "Grid exhausted at walker " << n << '\n';
                return 1;
            }
            auto &rotor = rotors[(y - 1) * width + x + half_width];
            const auto direction = rotor;
            rotor = (rotor + 1) % 4;
            x += dx[direction];
            y += dy[direction];
            ++steps;
        }

        if (std::abs(x) > half_width) {
            std::cerr << "Exit outside grid at walker " << n << '\n';
            return 1;
        }
        auto &hits = count[half_width + x];
        const int opposite = count[half_width - x];
        if (x < 0 && hits == 0 && opposite == 0) {
            std::cerr << "Negative first appearance at " << n << ", " << x << '\n';
            return 1;
        }
        ++hits;
        if (x != 0 && std::abs(hits - opposite) > 1) {
            std::cerr << "Pair discrepancy exceeds one at " << n << ", " << x << '\n';
            return 1;
        }
        if (x < 0 && hits > opposite && first_left_lead == 0) {
            first_left_lead = n;
            left_lead_coordinate = x;
        }
        balance += (x > 0) - (x < 0);
        if (balance < 0) {
            std::cerr << "Negative sign balance at " << n << '\n';
            return 1;
        }
        min_exit = std::min(min_exit, x);
        max_exit = std::max(max_exit, x);
        const long double discrepancy = count[half_width] - n * q_zero;
        min_discrepancy = std::min(min_discrepancy, discrepancy);
        max_discrepancy = std::max(max_discrepancy, discrepancy);
    }
    std::cout << "Checked " << walkers << " walkers in " << steps << " moves\n"
              << "Exit interval: " << min_exit << " to " << max_exit << '\n'
              << "Discrepancy at zero: " << min_discrepancy << " to " << max_discrepancy << '\n'
              << "First negative-side lead: walker " << first_left_lead
              << ", exit " << left_lead_coordinate << '\n';
}
