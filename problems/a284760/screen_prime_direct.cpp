#include <charconv>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string_view>
#include <vector>

using Word = std::uint64_t;
using Wide = unsigned __int128;

// Below this limit, both a sum of p reduced square residues and a sum
// of two reduced cube residues fit in a Word.
constexpr Word max_prime = (Word{1} << 21) - 1;

Word multiply_mod(Word lhs, Word rhs, Word modulus) {
    return static_cast<Wide>(lhs) * rhs % modulus;
}

Word power_mod(Word base, Word exponent, Word modulus) {
    Word result = 1;
    while (exponent != 0) {
        if (exponent % 2 != 0) {
            result = multiply_mod(result, base, modulus);
        }
        exponent /= 2;
        base = multiply_mod(base, base, modulus);
    }
    return result;
}

bool is_supported_prime(Word candidate) {
    if (candidate < 5 || candidate > max_prime || candidate % 2 == 0) {
        return false;
    }
    for (Word divisor = 3; divisor <= candidate / divisor; divisor += 2) {
        if (candidate % divisor == 0) {
            return false;
        }
    }
    return true;
}

void screen(Word prime) {
    const Word square = prime * prime;
    const Word cube = square * prime;
    const Word period = prime * (prime - 1);
    std::vector<Word> terms(prime);
    std::vector<Word> increments(prime);
    for (Word x = 1; x < prime; ++x) {
        terms[x] = power_mod(x, prime - 3, square);
        increments[x] = power_mod(x, 2 * prime, square);
    }

    Word square_survivors = 0;
    Word cube_survivors = 0;
    for (Word odd = 1; odd < prime; odd += 2) {
        Word sum = 0;
        for (Word x = 1; x < prime; ++x) {
            sum += terms[x];
            terms[x] = multiply_mod(terms[x], increments[x], square);
        }
        if (sum % square != 0) {
            continue;
        }

        ++square_survivors;
        const Word exponent = prime * odd - 3;
        sum = 0;
        for (Word x = 1; x < prime; ++x) {
            sum = (sum + power_mod(x, exponent, cube)) % cube;
        }
        if (sum == 0) {
            ++cube_survivors;
            std::cout << "Survivor " << prime << ' ' << exponent
                      << " gcd " << std::gcd(period, Word{6263} * 6262) << '\n';
        }
    }
    std::cout << "Direct " << prime << " square classes " << square_survivors
              << " cube classes " << cube_survivors << '\n';
}

int main(int argc, char **argv) {
    if (argc < 2) {
        std::cerr << "usage: screen_prime_direct PRIME [PRIME ...]\n";
        return 2;
    }
    for (int i = 1; i < argc; ++i) {
        const std::string_view input(argv[i]);
        Word prime = 0;
        const auto parsed = std::from_chars(input.data(), input.data() + input.size(), prime);
        if (parsed.ec != std::errc{} || parsed.ptr != input.data() + input.size()
            || !is_supported_prime(prime)) {
            std::cerr << "expected an odd prime from 5 through " << max_prime << ": " << input << '\n';
            return 2;
        }
        screen(prime);
    }
}
