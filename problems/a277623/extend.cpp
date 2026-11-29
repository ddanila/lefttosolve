// Exact greedy evaluation while terms fit within 18 decimal digits.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>

using Number = std::uint64_t;
constexpr int max_digits = 18;

int next_debt(int debt, int digit) {
    if (debt == 0) return digit % 2 ? digit : -1;
    return digit % 2 ? -1 : debt - 1;
}

class NextTerm {
public:
    NextTerm() {
        for (int remaining = 1; remaining <= max_digits; ++remaining) {
            for (int odd = 0; odd <= 1; ++odd) {
                for (int debt = 0; debt <= 9; ++debt) {
                    for (int digit = 0; digit <= 9; ++digit) {
                        int after = next_debt(debt, digit);
                        if (after < 0) continue;
                        if (remaining == 1 ? digit % 2 == odd
                                           : feasible[remaining - 1][odd][after]) {
                            feasible[remaining][odd][debt] = true;
                            break;
                        }
                    }
                }
            }
        }
    }

    Number at_least(Number minimum, int odd, int debt) const {
        const std::string lower = std::to_string(minimum);
        for (int digits = static_cast<int>(lower.size()); digits <= max_digits; ++digits) {
            Number result = fill(lower, digits, 0, odd, debt,
                                 digits == static_cast<int>(lower.size()), 0);
            if (result != 0) return result;
        }
        throw std::overflow_error("no eligible term within 18 digits");
    }

private:
    bool feasible[max_digits + 1][2][10] = {};

    Number fill(const std::string& lower, int digits, int position,
                int odd, int debt, bool tight, Number prefix) const {
        int lower_digit = tight ? lower[position] - '0' : (position == 0 ? 1 : 0);
        int remaining = digits - position - 1;
        for (int digit = lower_digit; digit <= 9; ++digit) {
            int after = next_debt(debt, digit);
            if (after < 0) continue;
            Number value = prefix * 10 + digit;
            if (remaining == 0) {
                if (digit % 2 == odd) return value;
            } else if (feasible[remaining][odd][after]) {
                Number result = fill(lower, digits, position + 1, odd, after,
                                     tight && digit == lower_digit, value);
                if (result != 0) return result;
            }
        }
        return 0;
    }
};

int consume(Number term, int debt) {
    for (char digit : std::to_string(term)) {
        debt = next_debt(debt, digit - '0');
        if (debt < 0) throw std::logic_error("invalid digit transition");
    }
    return debt;
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3 || (argc == 3 && std::string(argv[2]) != "--all")) {
        std::cerr << "Usage: extend TERM_COUNT [--all]\n";
        return 2;
    }
    const Number limit = std::stoull(argv[1]);
    if (limit == 0) return 0;
    const bool print_all = argc == 3;
    const NextTerm next;
    std::array<std::array<Number, 10>, 2> cursors{};
    // A word containing an odd digit is eligible at exactly one incoming debt.
    // All-even words can be eligible in several states, so track their use.
    std::unordered_set<Number> used_all_even;
    cursors[1][0] = 1;
    Number term_debt = 1;
    int digit_debt = 1;
    std::cout << "1 1 0\n";
    for (Number index = 2; index <= limit; ++index) {
        int odd = term_debt == 0;
        Number& cursor = cursors[odd][digit_debt];
        while (true) {
            cursor = next.at_least(cursor + 1, odd, digit_debt);
            if (!odd) {
                const std::string digits = std::to_string(cursor);
                bool all_even = digits.find_first_of("13579") == std::string::npos;
                if (all_even && !used_all_even.insert(cursor).second) continue;
            }
            break;
        }
        if (print_all || odd) std::cout << index << ' ' << cursor << ' ' << digit_debt << '\n';
        digit_debt = consume(cursor, digit_debt);
        term_debt = odd ? cursor : term_debt - 1;
    }
}
