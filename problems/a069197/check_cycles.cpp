#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string_view>
#include <unordered_map>
#include <vector>

using Integer = std::uint64_t;
using Wide = __uint128_t;
using Mask = std::uint32_t;
constexpr unsigned modulus = 6;
constexpr unsigned state_count = modulus * modulus;

unsigned divisor(Integer sum) {
    return sum % 3 == 0 ? 3 : (sum % 2 == 0 ? 2 : 1);
}

struct Matrix {
    Integer a = 1;
    Integer b = 0;
    Integer c = 0;
    Integer d = 1;

    Matrix append(unsigned step) const {
        return {step * c, step * d, a + c, b + d};
    }
};

std::vector<std::array<unsigned, 3>> make_automaton() {
    Mask primitive = 0;
    std::array<unsigned, state_count> labels{};
    std::array<Mask, state_count> successors{};
    for (unsigned a = 0; a < modulus; ++a) {
        for (unsigned b = 0; b < modulus; ++b) {
            if (std::gcd(std::gcd(a, b), modulus) != 1) {
                continue;
            }
            const unsigned id = a * modulus + b;
            primitive |= Mask(1) << id;
            const unsigned step = divisor(a + b);
            labels[id] = step - 1;
            for (unsigned lift = 0; lift < step; ++lift) {
                const unsigned c = ((a + b + lift * modulus) / step) % modulus;
                successors[id] |= Mask(1) << (b * modulus + c);
            }
        }
    }

    // Zero is the dead state. State one permits any primitive residue pair.
    std::vector<Mask> sets{0, primitive};
    std::unordered_map<Mask, unsigned> number{{0, 0}, {primitive, 1}};
    std::vector<std::array<unsigned, 3>> next(1);
    for (std::size_t state = 1; state < sets.size(); ++state) {
        std::array<Mask, 3> reached{};
        for (unsigned i = 0; i < state_count; ++i) {
            if (sets[state] & (Mask(1) << i)) {
                reached[labels[i]] |= successors[i];
            }
        }
        std::array<unsigned, 3> transitions{};
        for (unsigned label = 0; label < 3; ++label) {
            auto [entry, inserted] = number.try_emplace(reached[label], sets.size());
            if (inserted) {
                sets.push_back(reached[label]);
            }
            transitions[label] = entry->second;
        }
        next.push_back(transitions);
    }
    return next;
}

void check_height(unsigned height) {
    // A trajectory leaving the box cannot belong to a cycle confined to it.
    const std::size_t width = height;
    std::vector<std::uint8_t> visited(width * width);
    std::vector<std::size_t> path;
    unsigned cycles = 0;
    for (unsigned a = 1; a <= height; ++a) {
        for (unsigned b = 1; b <= height; ++b) {
            std::size_t index = (a - 1) * width + (b - 1);
            if (visited[index] != 0 || std::gcd(a, b) != 1) {
                continue;
            }
            path.clear();
            Integer x = a;
            Integer y = b;
            while (y <= height && visited[index] == 0) {
                visited[index] = 1;
                path.push_back(index);
                const Integer sum = x + y;
                x = y;
                y = sum / divisor(sum);
                index = (x - 1) * width + (y - 1);
            }
            if (y <= height && visited[index] == 1) {
                ++cycles;
                auto first = path.size();
                do {
                    --first;
                } while (path[first] != index);
                std::cout << "Cycle " << path.size() - first << ": " << x << ' ' << y << '\n';
            }
            for (auto item : path) {
                visited[item] = 2;
            }
        }
    }
    std::cout << "Height " << height << ": " << cycles << " primitive cycles\n";
}

int main(int argc, char** argv) {
    unsigned bound = 0;
    const bool height_mode = argc == 3 && std::string_view(argv[1]) == "--height";
    const std::string_view input = argc == 2 ? argv[1] : height_mode ? argv[2] : "";
    const auto parsed = std::from_chars(input.data(), input.data() + input.size(), bound);
    if (parsed.ec != std::errc{} || parsed.ptr != input.data() + input.size() ||
        bound == 0 || (!height_mode && bound > 32)) {
        std::cerr << "Usage: check-cycles MAX_PERIOD (1 to 32) or check-cycles --height MAX_ENTRY\n";
        return 2;
    }
    if (height_mode) {
        check_height(bound);
        return 0;
    }
    const auto automaton = make_automaton();
    std::vector<unsigned> word(bound + 1);
    for (unsigned length = 1; length <= bound; ++length) {
        Integer words = 0;
        Integer trace_hits = 0;
        Integer cycles = 0;
        auto visit = [&](auto&& recurse, unsigned index, unsigned period, unsigned state,
                         Matrix matrix, Integer denominator) -> void {
            if (index <= length) {
                // Generate the lexicographically least rotation of each word.
                const unsigned previous = word[index - period];
                for (unsigned symbol = previous; symbol < 3; ++symbol) {
                    const unsigned next = automaton[state][symbol];
                    if (next != 0) {
                        word[index] = symbol;
                        recurse(recurse, index + 1, symbol == previous ? period : index,
                                next, matrix.append(symbol + 1), denominator * (symbol + 1));
                    }
                }
                return;
            }
            if (length % period != 0) {
                return;
            }
            ++words;
            const Integer wanted = length % 2 == 0 ? denominator + 1 : denominator - 1;
            if (matrix.a + matrix.d != wanted || denominator <= matrix.a) {
                return;
            }
            ++trace_hits;
            const Integer common = std::gcd(matrix.b, denominator - matrix.a);
            const Integer x = matrix.b / common;
            const Integer y = (denominator - matrix.a) / common;
            Wide a = x;
            Wide b = y;
            for (unsigned i = 1; i <= length; ++i) {
                const Wide sum = a + b;
                const unsigned step = divisor(static_cast<Integer>(sum % 6));
                if (step != word[i] + 1) {
                    return;
                }
                a = b;
                b = sum / step;
                if (a == x && b == y) {
                    if (i == length) {
                        ++cycles;
                        std::cout << "Cycle " << length << ": " << x << ' ' << y << '\n';
                    }
                    return;
                }
            }
        };
        visit(visit, 1, 1, 1, Matrix{}, 1);
        std::cout << "Period " << length << ": " << words << " words, "
                  << trace_hits << " trace hits, " << cycles << " primitive cycles\n";
    }
}
