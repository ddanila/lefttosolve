// Check the data in minho1511's A259783 archive by matching one row at a time.
// The mask marks FREE columns. Its high bit describes the last column already
// introduced. The next fresh column is one position beyond that bit.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

constexpr unsigned width = 10, prime = 65521, count = 185900;
constexpr unsigned fresh = 1u << (2 * width);
constexpr unsigned initial = fresh - (1u << width);
using Sources = std::array<unsigned, width + 1>;
static_assert(sizeof(unsigned) >= 4);
static_assert((width + 1) * (prime - 1) <= std::numeric_limits<unsigned>::max());

int main(int argc, char **argv) {
    if (argc != 2) throw std::invalid_argument("pass the terms file");
    std::ifstream input(argv[1], std::ios::binary);
    if (!input) throw std::runtime_error("cannot open the terms");
    std::vector<unsigned> index(fresh);
    unsigned states = 0;
    for (unsigned m = 0; m < fresh; ++m)
        if (std::popcount(m) == width) index[m] = ++states;
    if (states != 184756) throw std::logic_error("wrong state count");
    // Reserve index 0 as an always-zero sentinel for unused source slots.
    std::vector<Sources> incoming(states + 1);
    std::vector<unsigned> size(states + 1);
    for (unsigned free = 0; free < fresh; ++free) {
        if (!index[free]) continue;
        unsigned available = free | fresh;
        // The oldest column cannot be used later. The diagonal is forbidden.
        unsigned choices = free & 1 ? 1 : available & ~(1u << width);
        while (choices != 0) {
            unsigned bit = choices & -choices;
            choices -= bit;
            unsigned dest = index[(available ^ bit) >> 1];
            if (!dest) throw std::logic_error("invalid successor");
            incoming[dest].at(size[dest]++) = index[free];
        }
    }
    std::vector<unsigned> direct, many;
    for (unsigned i = 1; i <= states; ++i) {
        if (!size[i]) throw std::logic_error("unreachable state");
        (size[i] == 1 ? direct : many).push_back(i);
    }
    std::vector<std::uint16_t> cur(states + 1), next(states + 1);
    cur[index[initial]] = 1;
    for (unsigned n = 0; n < count; ++n) {
        int lo = input.get(), hi = input.get();
        if (lo < 0 || hi < 0 || lo + 256 * hi != cur[index[initial]]) {
            std::cerr << "Mismatch at n = " << n << '\n';
            return 1;
        }
        if (n + 1 == count) break;
        for (auto dest : direct) next[dest] = cur[incoming[dest][0]];
        for (auto dest : many) {
            unsigned sum = 0;
            for (auto source : incoming[dest]) sum += cur[source];
            next[dest] = sum % prime;
        }
        cur.swap(next);
    }
    if (input.get() != std::char_traits<char>::eof() || !input.eof() || input.bad())
        throw std::runtime_error("wrong input length");
    std::cout << states << " states, all " << count << " terms match modulo " << prime << '\n';
}
