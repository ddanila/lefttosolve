// Search a 5 by 5 square-additive grid with two reciprocal pairs on each side.
// See README.md for the change of variables and the exact search domain.
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using Wide = unsigned __int128;
struct Term {
    Word num, hyp;
    Word den() const { return hyp * hyp; }
};

// A floating estimate only seeds the integer square root.
bool square(Wide n) {
    Word r = static_cast<Word>(std::sqrt(static_cast<long double>(n)));
    while (Wide(r) * r > n) --r;
    while (Wide(r + 1) * (r + 1) <= n) ++r;
    return Wide(r) * r == n;
}

bool adjacent(Term a, Term b) {
    Wide d = Wide(a.den()) * b.den(), x = Wide(a.num) * b.num;
    return square(d + x) && square(d - x);
}

std::vector<Term> generate(Word limit) {
    std::vector<Term> terms;
    for (Word m = 2; m * m < limit; ++m)
        for (Word n = 1 + m % 2; n < m && m*m+n*n <= limit; n += 2)
            if (std::gcd(m, n) == 1)
                terms.push_back({4*m*n*(m*m-n*n), m*m+n*n});
    return terms;
}

// Projective residues index the rows. A zero denominator uses the
// last row. Dropping that test on either endpoint is conservative.
struct Sieve {
    std::vector<unsigned char> rows;
    std::vector<Word> words;
    std::size_t stride;
    Sieve(int p, const std::vector<Term> &a) : stride((a.size() + 63) / 64) {
        std::vector<int> inv(p, p);
        std::vector<bool> sq(p);
        for (int i = 0; i < p; ++i) {
            sq[i*i%p] = true;
            for (int j = 1; j < p; ++j)
                if (i*j%p == 1) inv[i] = j;
        }
        for (Term z : a) {
            int b = inv[z.den() % p];
            rows.push_back(b == p ? p : (z.num % p) * b % p);
        }
        words.assign((p+1)*stride, 0);
        std::vector<bool> ok(p);
        for (int x = 0; x < p; ++x)
            ok[x] = sq[(p+1-x)%p] && sq[(1+x)%p];
        for (int x = 0; x <= p; ++x) {
            std::vector<bool> pass(p+1, true);
            if (x != p)
                for (int y = 0; y < p; ++y) pass[y] = ok[x*y%p];
            for (std::size_t i = 0; i < a.size(); ++i)
                if (pass[rows[i]])
                    words[x*stride + i/64] |= Word(1) << (i%64);
        }
    }
    const Word* mask(std::size_t i) const {
        return words.data() + rows[i]*stride;
    }
};

using Edge = std::pair<int,int>;
std::set<Edge> run(const std::vector<Term>& a) {
    constexpr std::array primes{19, 11, 43, 29, 59, 37, 67, 83, 53, 61, 71, 79, 103, 107, 131, 139, 151, 163};
    std::vector<Sieve> sieve;
    for (int p : primes) sieve.emplace_back(p, a);
    std::array<const Word*,primes.size()> m{};
    std::set<Edge> out;
    Word passed = 0;
    for (std::size_t i = 0; i < a.size(); ++i) {
        for (std::size_t k = 0; k < m.size(); ++k) m[k] = sieve[k].mask(i);
        for (std::size_t j = 0; j <= i/64; ++j) {
            Word b = m[0][j] & m[1][j] & m[2][j] & m[3][j] & m[4][j] & m[5][j];
            for (std::size_t k = 6; b && k < m.size(); ++k) b &= m[k][j];
            for (; b; b &= b-1) {
                std::size_t l = j*64 + std::countr_zero(b);
                if (l > i) break;
                ++passed;
                if (adjacent(a[i], a[l])) out.emplace(l,i);
            }
        }
    }
    std::cout << a.size() << " terms, " << Word(a.size())*(a.size()+1)/2
              << " pairs, " << passed << " survivors, " << out.size() << " edges\n";
    return out;
}

void selftest() {
    auto a = generate(5000);
    std::set<Edge> direct;
    std::set<std::pair<Word,Word>> seen;
    for (std::size_t i = 0; i < a.size(); ++i) {
        Term x = a[i];
        if (!square(x.den()-x.num) || !square(x.den()+x.num) ||
            std::gcd(x.num,x.den())!=1 || !seen.emplace(x.num,x.hyp).second)
            throw std::logic_error("malformed term");
    }
    // Check parameter coverage independently. When t is in lowest
    // terms, the denominator of 1-t is h^2 as well. Choose its numerator
    // v^2 and check whether 2 h^2 - v^2 is a square.
    std::set<std::pair<Word,Word>> expected;
    for (Word h=2; h<=5000; ++h)
        for (Word v=1; v<h; ++v)
            if (square(2*h*h-v*v) && std::gcd(v,h)==1)
                expected.emplace(h*h-v*v,h);
    if (expected != seen) throw std::logic_error("incomplete parameter list");
    // Extra controls give a nonempty result even if the actual graph
    // is edgeless. Both 0 and 1 are adjacent to every generated term.
    a.push_back({0,1});
    a.push_back({1,1});
    // Also test a nontrivial product, (24/25)(125/169) = 120/169.
    a.push_back({125,13});
    if (a.front().num != 24 || !adjacent(a.front(),a.back()))
        throw std::logic_error("positive control failed");
    for (int i=0; i<int(a.size()); ++i)
        for (int j=0; j<=i; ++j)
            if (adjacent(a[j],a[i])) direct.emplace(j,i);
    if (direct.size() < 2 * seen.size() + 3 || run(a) != direct)
        throw std::logic_error("sieve mismatch");
}

int main(int argc, char **argv) {
    if (argc!=2) return 2;
    Word limit=std::stoull(argv[1]);
    if (limit<5 || limit>30000000) return 2;
    selftest();
    auto a = generate(limit);
    auto edges = run(a);
    for (auto [x,y]:edges)
        std::cout << a[x].num << "/" << a[x].den() << " "
                  << a[y].num << "/" << a[y].den() << "\n";
}
