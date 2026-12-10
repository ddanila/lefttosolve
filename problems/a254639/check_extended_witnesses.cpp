#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>

int main() {
    constexpr int limit = 2'500'000;
    constexpr int target = 1000;
    std::vector<int> pairs(limit + 1);
    for (int y = 0; y * (3 * y + 2) <= limit; ++y)
        for (int z = 0; y * (3 * y + 2) + z * (3 * z - 2) <= limit; ++z)
            ++pairs[y * (3 * y + 2) + z * (3 * z - 2)];
    std::vector<int> counts(limit + 1);
    for (int x = 0; x * (x + 1) / 2 <= limit; ++x) {
        const int offset = x * (x + 1) / 2;
        for (int m = offset; m <= limit; ++m)
            counts[m] += pairs[m - offset];
    }
    for (int m = 0; m <= limit; ++m) {
        const int required = m > 35 ? 2 : 1;
        if (counts[m] < required) {
            std::cerr << "A254631 fails at " << m << " with count " << counts[m] << '\n';
            return 1;
        }
    }
    std::cout << "Checked both A254631 inequalities through argument " << limit << '\n';
    std::vector<int> boundary(limit + 1);
    for (int x = 0; x * (x + 1) / 2 <= limit; ++x) {
        const int offset = x * (x + 1) / 2;
        for (int y = 0; offset + y * (3 * y + 2) <= limit; ++y)
            ++boundary[offset + y * (3 * y + 2)];
    }
    std::vector<int> no_cone, one_cone;
    for (int m = 0; m <= limit; ++m) {
        const int cone = counts[m] - boundary[m];
        assert(cone >= 0);
        if (cone == 0) no_cone.push_back(m);
        if (cone == 1) one_cone.push_back(m);
    }
    assert((no_cone == std::vector<int>{0, 3, 5, 10, 15, 33}));
    assert((one_cone == std::vector<int>{
        1, 2, 4, 6, 8, 12, 13, 17, 19, 20, 25, 26, 28, 30, 31, 35,
        39, 48, 50, 59, 88, 105, 110, 158, 208
    }));
    std::cout << "Checked open-sector exceptions through argument " << limit << '\n';

    std::vector<int> witness(target + 1);
    for (int m = 1; m <= limit; ++m) {
        const int count = counts[m];
        if (count > 0 && count <= target && witness[count] == 0) witness[count] = m;
    }
    assert(witness[100] == 20476);
    for (int count = 1; count <= target; ++count) {
        if (witness[count] == 0) {
            std::cerr << "No witness for " << count << " through " << limit << '\n';
            return 1;
        }
    }
    const int maximum_witness = *std::max_element(witness.begin(), witness.end());
    std::cout << "Found all counts through " << target << " by argument "
              << maximum_witness << '\n';
    for (int count : {160, 200, 300, 400, 500, 750, 1000})
        std::cout << count << ' ' << witness[count] << '\n';
}
