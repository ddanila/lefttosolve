#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using Word = std::uint64_t;
constexpr unsigned word_bits = 64;

std::vector<unsigned> primes_through(unsigned limit) {
    std::vector<bool> composite(limit + 1);
    std::vector<unsigned> primes;
    for (unsigned p = 2; p <= limit; ++p) {
        if (composite[p]) {
            continue;
        }
        primes.push_back(p);
        for (Word multiple = Word(p) * p; multiple <= limit; multiple += p) {
            composite[multiple] = true;
        }
    }
    return primes;
}

// The Stewart–Sierpiński criterion admits the next prime p precisely
// when p <= sigma of the processed prefix plus one. Increasing indices
// give each practical number exactly once.
void mark_practical(unsigned limit, const std::vector<unsigned>& primes,
                    std::vector<Word>& practical, Word value, Word sigma,
                    std::size_t next_prime) {
    practical[value / word_bits] |= Word(1) << (value % word_bits);
    for (std::size_t i = next_prime; i < primes.size(); ++i) {
        const Word p = primes[i];
        if (p > sigma + 1 || p > limit / value) {
            break;
        }
        Word power = p;
        Word prime_sigma = 1 + p;
        while (power <= limit / value) {
            mark_practical(limit, primes, practical, value * power, sigma * prime_sigma, i + 1);
            power *= p;
            prime_sigma += power;
        }
    }
}

// A practical 2,5-smooth base B certifies Bq whenever q <= sigma(B)+1.
void mark_smooth_base_multiples(unsigned limit, std::vector<Word>& practical) {
    practical.front() |= Word(1) << 1;
    for (Word binary = 2; binary <= limit; binary *= 2) {
        for (Word quinary = 1; quinary <= limit / binary; quinary *= 5) {
            if (binary == 2 && quinary != 1) {
                break;
            }
            const Word base = binary * quinary;
            const Word sigma = (2 * binary - 1) * ((5 * quinary - 1) / 4);
            for (Word q = 1; q <= sigma + 1 && q <= limit / base; ++q) {
                const Word m = base * q;
                practical[m / word_bits] |= Word(1) << (m % word_bits);
            }
        }
    }
}

bool certify_with_one_prime(Word m) {
    if (m == 1) {
        return true;
    }
    if (m % 2 != 0) {
        return false;
    }
    Word binary = 1;
    while (m % 2 == 0) {
        m /= 2;
        binary *= 2;
    }
    Word quinary = 1;
    if (binary >= 4) {
        while (m % 5 == 0) {
            m /= 5;
            quinary *= 5;
        }
    }
    const Word sigma = (2 * binary - 1) * ((5 * quinary - 1) / 4);
    if (m <= sigma + 1) {
        return true;
    }
    for (Word p = 3; p * p <= m && p <= sigma + 1; p += 2) {
        if (m % p != 0) {
            continue;
        }
        // The first divisor is prime. Absorb its whole power before
        // applying the practical multiplication bound to the cofactor.
        Word power = 1;
        do {
            m /= p;
            power *= p;
        } while (m % p == 0);
        const Word prime_sigma = (p * power - 1) / (p - 1);
        return m <= sigma * prime_sigma + 1;
    }
    return false;
}

unsigned witnesses_with_one_prime(Word n) {
    unsigned count = certify_with_one_prime(n);
    for (Word k = 1; count < 2; ++k) {
        const Word positive = k * (5 * k - 3) / 2;
        if (positive >= n) {
            break;
        }
        count += certify_with_one_prime(n - positive);
        const Word negative = k * (5 * k + 3) / 2;
        if (negative < n && count < 2) {
            count += certify_with_one_prime(n - negative);
        }
    }
    return count;
}

struct Offset {
    unsigned whole_words;
    unsigned shift;

    explicit Offset(unsigned value) : whole_words(value / word_bits), shift(value % word_bits) {}
};

Word shifted_word(const std::vector<Word>& practical, unsigned index, Offset offset) {
    if (index < offset.whole_words) {
        return 0;
    }
    const unsigned source = index - offset.whole_words;
    Word hits = practical[source] << offset.shift;
    if (source != 0 && offset.shift != 0) {
        hits |= practical[source - 1] >> (word_bits - offset.shift);
    }
    return hits;
}

void add_offsets(const std::vector<Word>& practical, Offset positive, Offset negative,
                 std::vector<Word>& seen, std::vector<Word>& repeated,
                 std::vector<unsigned>& active) {
    std::size_t next = 0;
    for (unsigned index : active) {
        const Word first = shifted_word(practical, index, positive);
        const Word second = shifted_word(practical, index, negative);
        const Word hits = first | second;
        // A bit hit by both offsets has two distinct witnesses even if
        // neither one had been seen before.
        repeated[index] |= (seen[index] & hits) | (first & second);
        seen[index] |= hits;
        // Once all relevant bits have two witnesses, later offsets cannot
        // change the classification of any number in this word.
        if (repeated[index] != ~Word(0)) {
            active[next++] = index;
        }
    }
    active.resize(next);
}

void print_moments(unsigned limit, const std::vector<Word>& practical) {
    std::vector<unsigned> offsets{0};
    for (Word k = 1; ; ++k) {
        const Word positive = k * (5 * k - 3) / 2;
        if (positive >= limit) {
            break;
        }
        offsets.push_back(positive);
        const Word negative = k * (5 * k + 3) / 2;
        if (negative < limit) {
            offsets.push_back(negative);
        }
    }

    std::vector<unsigned> counts(limit + 1);
    for (unsigned summand = 1; summand <= limit; ++summand) {
        if (!(practical[summand / word_bits] & (Word(1) << (summand % word_bits)))) {
            continue;
        }
        for (const unsigned offset : offsets) {
            if (offset > limit - summand) {
                break;
            }
            ++counts[summand + offset];
        }
    }

    Word first = 0, second = 0;
    for (const Word count : counts) {
        first += count;
        second += count * count;
    }
    std::cout << "Limit: " << limit
              << "\nSum of representation counts: " << first
              << "\nSum of squared representation counts: " << second << '\n';
}

int main(int argc, char** argv) {
    unsigned limit = 0;
    const std::string_view mode = argc == 3 ? argv[2] : "";
    const bool moments = mode == "--moments";
    const bool one_prime = mode == "--one-prime";
    const bool smooth_base = mode == "--smooth-only" || one_prime;
    const std::string_view input = (argc == 2 || smooth_base || moments) ? argv[1] : "";
    const auto parsed = std::from_chars(input.data(), input.data() + input.size(), limit);
    if (parsed.ec != std::errc{} || parsed.ptr != input.data() + input.size() ||
        limit == 0 || limit > (moments ? 10000000 : 1000000000)) {
        std::cerr << "Usage: check-representations LIMIT (1 to 1000000000) [--smooth-only | --one-prime | --moments]\n"
                     "       --moments supports limits through 10000000.\n";
        return 2;
    }

    std::vector<Word> practical(limit / word_bits + 1);
    if (smooth_base) {
        mark_smooth_base_multiples(limit, practical);
    } else {
        // Beyond 2, the largest prime factor of a practical number is at most half the number.
        auto primes = primes_through(limit / 2 < 2 ? 2 : limit / 2);
        mark_practical(limit, primes, practical, 1, 1, 0);
    }
    if (moments) {
        print_moments(limit, practical);
        return 0;
    }
    std::vector<Word> seen = practical;
    std::vector<Word> repeated(practical.size());
    repeated.front() |= 1; // Zero is outside the checked interval.
    const unsigned last_bit = limit % word_bits;
    if (last_bit < word_bits - 1) {
        repeated.back() |= ~Word(0) << (last_bit + 1);
    }
    std::vector<unsigned> active;
    active.reserve(practical.size());
    for (unsigned i = 0; i < practical.size(); ++i) {
        active.push_back(i);
    }
    for (Word index = 1; ; ++index) {
        const Word positive = index * (5 * index - 3) / 2;
        if (positive >= limit) {
            break;
        }
        const Word negative = index * (5 * index + 3) / 2;
        // Offsets beyond the bitmap return zero for every destination.
        add_offsets(practical, Offset(positive), Offset(negative), seen, repeated, active);
    }

    unsigned practical_count = 0;
    unsigned missing = 0;
    unsigned singletons = 0;
    unsigned last_missing = 0;
    unsigned last_singleton = 0;
    if (!smooth_base) {
        std::cout << "Singletons:";
    }
    for (unsigned n = 1; n <= limit; ++n) {
        const auto i = n / word_bits;
        const auto mask = Word(1) << (n % word_bits);
        practical_count += (practical[i] & mask) != 0;
        if (repeated[i] & mask) {
            continue;
        }
        const unsigned witnesses = one_prime ? witnesses_with_one_prime(n) : bool(seen[i] & mask);
        if (witnesses == 0) {
            ++missing;
            last_missing = n;
        } else if (witnesses == 1) {
            ++singletons;
            last_singleton = n;
            if (!smooth_base) {
                std::cout << ' ' << n;
            }
        }
    }
    if (!smooth_base) {
        std::cout << '\n';
    }
    const char* summand_label = "\nPractical numbers: ";
    if (one_prime) {
        summand_label = "\nSmooth seed summands: ";
    } else if (smooth_base) {
        summand_label = "\nCertified summands: ";
    }
    std::cout << "Limit: " << limit
              << summand_label << practical_count
              << "\nMissing: " << missing
              << "\nSingleton count: " << singletons << '\n';
    if (smooth_base) {
        std::cout << "Last missing: " << last_missing
                  << "\nLast singleton: " << last_singleton << '\n';
    }
    return 0;
}
