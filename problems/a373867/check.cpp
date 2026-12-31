// Independent check of the integer searches for A373867. Requires GMP.
#include <gmpxx.h>
#ifdef NDEBUG
#error "Run the checks with assertions enabled"
#endif
#include <cassert>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using Integer = mpz_class;
using Pair = std::pair<unsigned, unsigned>;

static Integer power(unsigned x, unsigned y) {
    Integer result;
    mpz_ui_pow_ui(result.get_mpz_t(), x, y);
    return result;
}

static bool perfect_power(const Integer &z) {
    return mpz_perfect_power_p(z.get_mpz_t()) != 0;
}

static bool square(const Integer &z) {
    return mpz_perfect_square_p(z.get_mpz_t()) != 0;
}

static bool twelfth_power(const Integer &z) {
    Integer r;
    return mpz_root(r.get_mpz_t(), z.get_mpz_t(), 12) != 0;
}

int main() {
    unsigned count = 0, states = 0, candidates = 0;
    std::vector<Pair> hits, exceptional, values;
    for (unsigned y = 3; y <= 550; ++y) {
        const auto limit = y <= 400 ? y-1 : 11U;
        for (unsigned x = 2; x <= limit; ++x) {
            Integer z = power(y, x) + power(x, y);
            ++count;
            if (perfect_power(z)) hits.emplace_back(x, y);
            if (z == 32 || z == 100) values.emplace_back(x, y);
        }
    }
    assert(count == 80901);
    assert((hits == std::vector<Pair>{{2, 4}, {2, 6}}));
    assert(hits == values);
    assert(power(2, 4) + power(4, 2) == power(2, 5));
    assert(power(2, 6) + power(6, 2) == power(10, 2));
    std::cout << count << " Leyland pairs and " << hits.size() << " hits\n";

    // In the quadratic exceptional case, the positive reduced ratio
    // must be 64 or 46656 times a rational twelfth power. Reducing
    // fractions avoids conventions about negative valuations.
    for (unsigned v = 2; v <= 9; ++v) {
        for (unsigned u = 1; u < v; ++u) {
            if (std::gcd(u, v) != 1) continue;
            for (unsigned d = 1; d <= 80; ++d) {
                unsigned x = d*u, y = d*v;
                if (x < 12 || y <= 400) continue;
                ++states;
                Integer a = power(x, y), b = power(y, x);
                Integer g = gcd(a, b), A = a/g, D = b/g;
                assert(A > D);
                if (gcd(g, Integer(A+D)) > 1) {
                    ++candidates;
                    assert(y >= (1U << v));
                }
                for (unsigned k : {64U, 46656U}) {
                    Integer denom = k*D, c = gcd(A, denom);
                    if (twelfth_power(A/c) && twelfth_power(denom/c)) {
                        assert(A == power(2, 1242)*power(3, 378)*D);
                        exceptional.emplace_back(x, y);
                    }
                }
            }
        }
    }
    assert(states == 502 && candidates == 0);
    assert((exceptional == std::vector<Pair>{{216, 486}}));
    std::cout << states << " triples, " << candidates << " with shared prime, "
              << exceptional.size() << " quadratic ratio\n";

    unsigned cullen = 0, woodall = 0;
    for (unsigned n = 1; n <= 400; ++n) {
        Integer mid = n*power(2, n);
        assert(perfect_power(mid+1) == (n == 2 || n == 3));
        assert(perfect_power(mid-1) == (n == 1));
        cullen += perfect_power(mid+1);
        woodall += perfect_power(mid-1);
    }
    assert(square(9) && square(25) && square(1));
    std::cout << "Through index 400: " << cullen << " Cullen and "
              << woodall << " Woodall hits\n";
}
