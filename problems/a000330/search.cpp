// Exhaustively search a cubic pyramidal height box using modular roots.
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <utility>
#include <vector>

using Wide = __int128_t;

Wide polynomial_times_six(long long r, long long n) {
    return static_cast<Wide>(n) * (n + 1) * ((r - 2) * n - (r - 5));
}

int residue(long long x, int mod) {
    return static_cast<int>((x % mod + mod) % mod);
}

int inverse_mod(int a, int modulus) {
    long long value = a, divisor = modulus;
    long long value_coefficient = 1, divisor_coefficient = 0;
    while (divisor != 0) {
        const long long quotient = value / divisor;
        const long long next = value % divisor;
        value = divisor;
        divisor = next;
        const long long next_coefficient = value_coefficient - quotient * divisor_coefficient;
        value_coefficient = divisor_coefficient;
        divisor_coefficient = next_coefficient;
    }
    if (value != 1) std::abort();
    return residue(value_coefficient, modulus);
}

using Polynomial = std::vector<int>;

int power_mod(int a, int exponent, int p) {
    int value = 1;
    while (exponent > 0) {
        if (exponent % 2 != 0) value = residue(1LL * value * a, p);
        a = residue(1LL * a * a, p);
        exponent /= 2;
    }
    return value;
}

void trim(Polynomial &a) {
    while (!a.empty() && a.back() == 0) a.pop_back();
}

Polynomial remainder(Polynomial a, const Polynomial &b, int p) {
    const auto inverse = b.back() == 1 ? 1 : power_mod(b.back(), p - 2, p);
    while (a.size() >= b.size()) {
        const auto shift = a.size() - b.size();
        const int coefficient = residue(1LL * a.back() * inverse, p);
        for (std::size_t j = 0; j < b.size(); ++j)
            a[j + shift] = residue(a[j + shift] - 1LL * coefficient * b[j], p);
        trim(a);
    }
    return a;
}

Polynomial multiply(const Polynomial &a, const Polynomial &b, const Polynomial &m, int p) {
    if (a.empty() || b.empty()) return {};
    Polynomial result(a.size() + b.size() - 1);
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < b.size(); ++j)
            result[i+j] = residue(result[i+j] + 1LL * a[i] * b[j], p);
    trim(result);
    return remainder(std::move(result), m, p);
}

Polynomial power_polynomial(Polynomial a, int exponent, const Polynomial &m, int p) {
    Polynomial result{1};
    while (exponent > 0) {
        if (exponent % 2 != 0) result = multiply(result, a, m, p);
        a = multiply(a, a, m, p);
        exponent /= 2;
    }
    return result;
}

Polynomial gcd_polynomial(Polynomial a, Polynomial b, int p) {
    trim(b);
    while (!b.empty()) {
        auto r = remainder(std::move(a), b, p);
        a = std::move(b);
        b = std::move(r);
    }
    const int inverse = power_mod(a.back(), p - 2, p);
    for (auto &x : a) x = residue(1LL * x * inverse, p);
    return a;
}

void split_roots(const Polynomial &f, int p, std::vector<int> &roots) {
    if (f.size() == 1) return;
    if (f.size() == 2) {
        roots.push_back(residue(-f.front(), p));
        return;
    }
    for (int shift = 0; shift < std::min(p, 32); ++shift) {
        auto power = power_polynomial({shift, 1}, (p - 1) / 2, f, p);
        if (power.empty()) power.resize(1);
        power[0] = residue(power[0] - 1, p);
        const auto g = gcd_polynomial(f, std::move(power), p);
        if (g.size() == 1 || g.size() == f.size()) continue;

        Polynomial rem = f;
        Polynomial quotient(f.size() - g.size() + 1);
        while (rem.size() >= g.size()) {
            const auto offset = rem.size() - g.size();
            quotient[offset] = rem.back();
            for (std::size_t i = 0; i < g.size(); ++i)
                rem[offset+i] = residue(rem[offset+i] - 1LL * quotient[offset] * g[i], p);
            trim(rem);
        }
        if (!rem.empty()) std::abort();
        split_roots(g, p, roots);
        split_roots(quotient, p, roots);
        return;
    }
    // Direct evaluation preserves completeness if the first shifts fail.
    for (int x = 0; x < p; ++x) {
        int value = 0;
        for (auto i = f.rbegin(); i != f.rend(); ++i)
            value = residue(1LL * x * value + *i, p);
        if (value == 0) roots.push_back(x);
    }
}

std::vector<int> prime_roots(int p, long long linear, long long constant) {
    std::vector<int> roots;
    if (p < 100) {
        for (long long x = 0; x < p; ++x)
            if (residue(x*x*x + linear*x + constant, p) == 0) roots.push_back(static_cast<int>(x));
    } else {
        // The gcd with X^p-X is the product of the distinct linear factors.
        const Polynomial f{residue(constant, p), residue(linear, p), 0, 1};
        auto frobenius = power_polynomial({0, 1}, p, f, p);
        frobenius.resize(std::max<std::size_t>(2, frobenius.size()));
        frobenius[1] = residue(frobenius[1] - 1, p);
        split_roots(gcd_polynomial(f, std::move(frobenius), p), p, roots);
    }
    return roots;
}

class ModularRoots {
public:
    ModularRoots(int limit, long long linear, long long constant) : factors(limit + 1), odd_roots(limit + 1),
        linear(linear), fixed(constant) {
        odd_roots[1] = {0};
        for (int p = 3; p <= limit; p += 2) {
            if (factors[p] != 0) continue;
            factors[p] = p;
            for (long long n = 1LL * p * p; n <= limit; n += 2LL * p)
                if (factors[n] == 0) factors[n] = p;
        }
    }

    void compute(int modulus) {
        const int prime = factors[modulus];
        const int previous = modulus / prime;
        auto &out = odd_roots[modulus];
        if (previous == 1) {
            out = prime_roots(prime, linear, fixed);
        } else if (previous % prime == 0) {
            // Lift by one base-prime digit, including the singular case.
            for (const long long x : odd_roots[previous]) {
                const Wide f = static_cast<Wide>(x)*x*x + linear*x + fixed;
                if (f % previous != 0) std::abort();
                const int correction = residue(static_cast<long long>((-f / previous) % prime), prime);
                const int derivative = residue(3*x*x + linear, prime);
                if (derivative != 0) {
                    const auto inverse = power_mod(derivative, prime - 2, prime);
                    out.push_back(static_cast<int>(x) + previous * residue(1LL * correction * inverse, prime));
                } else if (correction == 0) {
                    for (int digit = 0; digit < prime; ++digit) out.push_back(static_cast<int>(x) + previous * digit);
                }
            }
        } else {
            // Combine roots for coprime previous and prime by the CRT.
            const auto inverse = power_mod(previous % prime, prime - 2, prime);
            for (int x : odd_roots[previous])
                for (int y : odd_roots[prime])
                    out.push_back(x + previous * residue(1LL * (y - x) * inverse, prime));
        }
    }

    const std::vector<int> &at(int modulus) const { return odd_roots[modulus]; }

private:
    std::vector<int> factors;
    std::vector<std::vector<int>> odd_roots;
    long long linear;
    long long fixed;
};

bool read_integer(std::string_view text, long long &value) {
    const auto end = text.data() + text.size();
    const auto result = std::from_chars(text.data(), end, value);
    return result.ec == std::errc{} && result.ptr == end;
}

int main(int argc, char **argv) {
    long long r, target, bound;
    long long inner = -1;
    if ((argc != 4 && argc != 5) || !read_integer(argv[1], r) || !read_integer(argv[2], target) ||
        !read_integer(argv[3], bound) || r < 3 || r > 1000 || bound < 1 ||
        bound > 20000000 || target < -1000000 || target > 1000000 ||
        (argc == 5 && (!read_integer(argv[4], inner) || inner < 0 || inner >= bound))) {
        std::cerr << "Usage: search R TARGET HEIGHT [INNER_HEIGHT] (3 <= R <= 1000, "
                  << "|TARGET| <= 1000000, 1 <= HEIGHT <= 20000000, 0 <= INNER_HEIGHT < HEIGHT)\n";
        return 2;
    }
    const int order = static_cast<int>(r - 2);
    const long long modulus_limit = (2 * bound * order + 2) / (order % 2 == 0 ? 2 : 1);
    if (modulus_limit > 40000002) {
        std::cerr << "The order and height exceed the supported modulus bound.\n";
        return 2;
    }

    std::vector<Wide> terms(2 * bound + 1);
    for (long long c = -bound; c <= bound; ++c)
        terms[c + bound] = polynomial_times_six(r, c);

    const int limit = static_cast<int>(modulus_limit);
    // Every representation with s = a+b forces this cubic in X = order*c+1
    // to vanish modulo the odd part of order*s+2. The exact test below retains
    // the factor of three and the powers of two omitted by this sieve.
    ModularRoots roots(limit, 3 * order - 1LL * order * order - 3,
        6 - 9 * order + 3LL * order * order - 6LL * order * order * target);
    for (int m = 3; m <= limit; m += 2) roots.compute(m);

    long long rejected = 0;
    long long tested = 0;
    for (long long s = -2 * bound; s <= 2 * bound; ++s) {
        // By permutation symmetry, use a largest pair sum in absolute value.
        // Since 2a = (a+b) + (a+c) - (b+c), a witness outside the inner
        // box must have at least one pair sum of size ceil(2(inner+1)/3).
        if (3 * std::abs(s) < 2 * (inner + 1)) continue;
        const long long divisor = order * s + 2;
        if (divisor == 0) {
            for (long long c = -bound; c <= bound; ++c) {
                if (polynomial_times_six(r, s) + terms[c + bound] == 6 * target) {
                    // Here the pair contribution is independent of the split.
                    const long long a = std::min(bound, s + bound);
                    const long long b = s - a;
                    if (std::max({std::abs(a), std::abs(b), std::abs(c)}) <= inner) continue;
                    std::cout << a << ' ' << b << ' ' << c << '\n';
                    return 0;
                }
            }
            continue;
        }
        int mod = static_cast<int>(std::abs(divisor));
        while (mod % 2 == 0) mod /= 2;
        if (roots.at(mod).empty()) { ++rejected; continue; }

        // 6(P(a)+P(b)) = 6P(s) - 3(order*s+2)ab.
        const long long coefficient = 3 * divisor;
        const Wide constant = polynomial_times_six(r, s) - 6 * target;
        const auto inspect = [&](int rem) {
            const long long first = -bound + residue(rem + bound, mod);
            for (long long c = first; c <= bound; c += mod) {
                ++tested;
                const Wide numerator = constant + terms[c + bound];
                if (numerator % coefficient != 0) continue;
                const Wide product = numerator / coefficient;
                if (product < -bound * bound || product > bound * bound) continue;
                const long long discriminant = s * s - 4 * static_cast<long long>(product);
                if (discriminant < 0) continue;
                auto root = static_cast<long long>(std::sqrt(static_cast<long double>(discriminant)));
                while ((root + 1) * (root + 1) <= discriminant) ++root;
                while (root * root > discriminant) --root;
                if (root * root != discriminant || (s + root) % 2 != 0) continue;
                const auto a = (s + root) / 2;
                const auto b = s - a;
                if (std::abs(a) > bound || std::abs(b) > bound) continue;
                if (std::max({std::abs(a), std::abs(b), std::abs(c)}) <= inner) continue;
                if (terms[a + bound] + terms[b + bound] + terms[c + bound] != 6 * target)
                    std::abort();
                std::cout << a << ' ' << b << ' ' << c << '\n';
                return true;
            }
            return false;
        };

        const int inverse = inverse_mod(order, mod);
        for (int x : roots.at(mod))
            if (inspect(residue(1LL * (x - 1) * inverse, mod))) return 0;
    }
    std::cout << (inner < 0 ? "No representation in the box." : "No representation in the shell.")
              << " Rejected pair sums: " << rejected
              << "; tested (s,c) pairs: " << tested << '\n';
}
