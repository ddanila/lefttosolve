#include <algorithm>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <string_view>
#include <vector>

using Word = std::uint64_t;
constexpr unsigned word_bits = 64;

class Sequence {
    unsigned cap;
    unsigned previous = 0;
    Word suffix = 0;
    Word suffix_modulus = 10;
    std::vector<Word> forbidden;
    std::vector<Word> used;
    std::vector<unsigned> available_word;

    void forbid(unsigned bit) {
        forbidden[bit / word_bits] |= Word(1) << (bit % word_bits);
    }

    void append_digits(unsigned term) {
        for (char digit : std::to_string(term)) {
            suffix = (suffix * 10 + (digit - '0')) % suffix_modulus;
            for (Word power = 10; power <= suffix_modulus; power *= 10) {
                const Word difference = suffix % power;
                // Leading zeroes, if present, only repeat a shorter suffix.
                if (difference <= cap) {
                    forbid(cap - difference);
                    forbid(cap + difference);
                }
            }
        }
    }

    unsigned find_word(unsigned index) {
        while (available_word[index] != index) {
            available_word[index] = available_word[available_word[index]];
            index = available_word[index];
        }
        return index;
    }

    Word blocked_at(unsigned index) const {
        const unsigned bit = cap - previous + word_bits * index;
        const unsigned word = bit / word_bits;
        const unsigned shift = bit % word_bits;
        const Word low = forbidden[word] >> shift;
        return shift == 0 ? low : low | (forbidden[word + 1] << (word_bits - shift));
    }

public:
    explicit Sequence(unsigned maximum)
        : cap(maximum), forbidden(2 * cap / word_bits + 2), used(cap / word_bits + 1),
          available_word(used.size() + 1) {
        std::iota(available_word.begin(), available_word.end(), 0);
        used[0] = 1;
        const unsigned last_bit = cap % word_bits;
        if (last_bit < word_bits - 1) {
            used.back() |= ~Word(0) << (last_bit + 1);
        }
        while (suffix_modulus <= cap) {
            suffix_modulus *= 10;
        }
        append_digits(0);
    }

    unsigned next() {
        for (unsigned index = find_word(0); index < used.size(); index = find_word(index + 1)) {
            const Word free = ~(used[index] | blocked_at(index));
            if (free == 0) {
                continue;
            }
            const unsigned bit = std::countr_zero(free);
            used[index] |= Word(1) << bit;
            if (used[index] == ~Word(0)) {
                available_word[index] = find_word(index + 1);
            }
            previous = word_bits * index + bit;
            append_digits(previous);
            return previous;
        }
        return 0;
    }

    unsigned least_missing() {
        const unsigned index = find_word(0);
        return index < used.size() ? word_bits * index + std::countr_zero(~used[index]) : cap + 1;
    }
};

bool read_positive(const char* arg, unsigned& value) {
    const std::string_view input = arg;
    const auto parsed = std::from_chars(input.data(), input.data() + input.size(), value);
    return parsed.ec == std::errc{} && parsed.ptr == input.data() + input.size() &&
           0 < value && value <= 1'000'000'000;
}

int main(int argc, char** argv) {
    unsigned indices, cap;
    if (argc != 3 || !read_positive(argv[1], indices) || !read_positive(argv[2], cap)) {
        std::cerr << "Usage: check-prefix INDICES MAX_TERM (both between 1 and 1000000000)\n";
        return 2;
    }
    Sequence sequence(cap);
    unsigned maximum = 0;
    unsigned previous = 0;
    std::cout << "Fixed points: 0";
    for (unsigned index = 1; index <= indices; ++index) {
        previous = sequence.next();
        if (previous == 0) {
            std::cerr << "\nNo admissible term within MAX_TERM at index " << index << '\n';
            return 1;
        }
        maximum = std::max(maximum, previous);
        if (previous == index) {
            std::cout << ' ' << index;
        }
    }
    std::cout << "\nFinal term: " << previous << "\nMaximum: " << maximum
              << "\nLeast missing positive integer: " << sequence.least_missing() << '\n';
}
