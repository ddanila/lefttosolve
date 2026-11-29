#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

int main() {
    constexpr int side = 16384;
    constexpr int largest = 2 * side - 1;
    constexpr int number_of_states = side * side;
    enum Visit : std::uint8_t { unseen, on_path, explored };

    std::vector<Visit> marks(number_of_states, unseen);
    std::vector<int> path;
    for (int seed = 0; seed < number_of_states; ++seed) {
        int state = seed;
        path.clear();
        while (state >= 0 && marks[state] == unseen) {
            marks[state] = on_path;
            path.push_back(state);
            const int x = 2 * (state / side) + 1;
            const int y = 2 * (state % side) + 1;
            const int g = std::gcd(x, y);
            const int z = g + (x + y) / g;
            state = z > largest ? -1 : (y / 2) * side + z / 2;
        }
        if (state >= 0 && marks[state] == on_path) {
            std::cout << "Odd cycle at " << 2 * (state / side) + 1
                      << "," << 2 * (state % side) + 1 << '\n';
            return 1;
        }
        for (int visited : path) {
            marks[visited] = explored;
        }
    }
    std::cout << "No odd cycles contained in 1.." << largest << '\n';
}
