#include <array>
#include <cstdint>
#include <iostream>

int first_hit(std::uint64_t q) {
    const auto square = q * q;
    auto x = square;
    int count = 0;
    while (x != q) {
        x = (x + square / x) / 2;
        ++count;
    }
    return count;
}

int main() {
    constexpr std::uint64_t limit = 30'000'000;
    constexpr std::array<std::uint64_t, 3> expected{1984, 45904, 29977903};
    std::size_t dips = 0;
    int previous = first_hit(1);
    for (std::uint64_t q = 1; q < limit; ++q) {
        const int next = first_hit(q + 1);
        if (previous > next) {
            if (previous != next + 1 || dips >= expected.size() || expected[dips] != q) {
                std::cerr << "Unexpected decrease at " << q << '\n';
                return 1;
            }
            ++dips;
            std::cout << q << '\n';
        }
        previous = next;
    }
    if (dips != expected.size()) {
        std::cerr << "An expected decrease is missing\n";
        return 1;
    }
    std::cout << "Verified every adjacent pair of roots through " << limit << '\n';
}
