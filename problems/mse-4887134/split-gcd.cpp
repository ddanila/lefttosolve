#include <array>
#include <charconv>
#include <gmpxx.h>
#include <iostream>
#include <string_view>

namespace {

bool parse_unsigned(std::string_view input, unsigned &number) {
    const auto end = input.data() + input.size();
    const auto parsed = std::from_chars(input.data(), end, number);
    return parsed.ec == std::errc{} && parsed.ptr == end;
}

bool retained(unsigned row, unsigned col, bool filtered) {
    // The first two factors on each side make the previous product.
    if (row < 2 && col < 2) return false;
    // For a genuine factor the order of 3^exponent divides that of
    // 2^exponent, because 3 = -2^(-k) and the exponent is even.
    constexpr std::array<unsigned, 4> order{1, 3, 2, 6};
    return !filtered || order[row] % order[col] == 0;
}

bool split_linear(unsigned row, unsigned col, bool filtered) {
    return filtered && row == 3 && (col == 1 || col == 3);
}

std::array<mpz_class, 4> factors(const mpz_class &x, const std::array<bool, 4> &needed) {
    std::array<mpz_class, 4> result;
    if (needed[0]) result[0] = x - 1;
    if (needed[2]) result[2] = x + 1;
    if (needed[1] || needed[3]) {
        const mpz_class square = x*x;
        if (needed[1]) result[1] = square + x + 1;
        if (needed[3]) result[3] = square - x + 1;
    }
    return result;
}

} // namespace

int main(int argc, char **argv) {
    if (argc != 4 && argc != 6 && argc != 7) {
        std::cerr << "Usage: split-gcd V PRIOR full|filtered [ROW COL [left|right]]\n";
        return 2;
    }
    const bool single_pair = argc >= 6;
    const std::string_view side = argc == 7 ? argv[6] : "";
    const std::string_view mode = argv[3];
    const bool filtered = mode == "filtered";
    unsigned v;
    if (!parse_unsigned(argv[1], v) || v < 4 || v > (single_pair ? 33 : 32) ||
        (!filtered && mode != "full")) return 2;
    mpz_class prior;
    if (mpz_set_str(prior.get_mpz_t(), argv[2], 10) != 0 || prior <= 0) return 2;

    unsigned selected_row = 0, selected_col = 0;
    if (single_pair && (!parse_unsigned(argv[4], selected_row) || !parse_unsigned(argv[5], selected_col) ||
        selected_row >= 4 || selected_col >= 4 || !retained(selected_row, selected_col, filtered))) return 2;
    if (argc == 7 && ((side != "left" && side != "right") ||
        !split_linear(selected_row, selected_col, filtered))) return 2;

    std::array<bool, 16> selected{};
    std::array<bool, 4> need_a{}, need_b{};
    bool need_bases = false;
    for (unsigned i = 0; i < selected.size(); ++i) {
        const unsigned row = i / 4, col = i % 4;
        if (single_pair && (row != selected_row || col != selected_col)) continue;
        if (!retained(row, col, filtered)) continue;
        selected[i] = true;
        need_a[row] = true;
        if (split_linear(row, col, filtered)) need_bases = true;
        else need_b[col] = true;
    }

    const unsigned long exponent = 1UL << (v - 2);
    mpz_class A, B;
    mpz_setbit(A.get_mpz_t(), exponent);
    mpz_ui_pow_ui(B.get_mpz_t(), 3, exponent);
    const auto a = factors(A, need_a);
    const auto b = factors(B, need_b);
    if (!need_bases) {
        A = mpz_class{};
        B = mpz_class{};
    }

    // A prime common to the two products is neither 2 nor 3. At such a
    // prime the four factors on each side are mutually exclusive.
    std::array<mpz_class, 16> gcd;
    #pragma omp parallel for schedule(dynamic) if(!single_pair)
    for (unsigned i = 0; i < gcd.size(); ++i) {
        if (!selected[i]) continue;
        const unsigned row = i / 4, col = i % 4;
        if (split_linear(row, col, filtered)) {
            // Modulo A²−A+1 the quadratic in B factors into two
            // linear expressions. Their common prime factors divide 3,
            // which does not divide the original polynomial in B.
            gcd[i] = 1;
            mpz_class term;
            if (side != "right") {
                term = B - A;
                if (col == 1) ++term;
                mpz_gcd(gcd[i].get_mpz_t(), a[row].get_mpz_t(), term.get_mpz_t());
            }
            if (side != "left") {
                term = B + A;
                if (col == 3) --term;
                mpz_class second;
                mpz_gcd(second.get_mpz_t(), a[row].get_mpz_t(), term.get_mpz_t());
                gcd[i] *= second;
            }
        } else {
            mpz_gcd(gcd[i].get_mpz_t(), a[row].get_mpz_t(), b[col].get_mpz_t());
        }
        #pragma omp critical
        {
            std::cout << row << ' ' << col << ' ';
            if (!side.empty()) std::cout << side << ' ';
            std::cout << gcd[i] << std::endl;
        }
    }
    if (single_pair) return 0;
    for (unsigned i = 0; i < gcd.size(); ++i)
        if (selected[i]) prior *= gcd[i];
    std::cout << mode << ' ' << v << ' ' << prior << '\n';
}
