// All square-additive 5 x 5 extensions of a prescribed positive gap.
// Compile with g++ -std=c++20 -O3 -Wall -Wextra -Werror.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <string>
#include <set>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
using Columns = std::vector<int>;
using Factors = std::vector<U>;

constexpr U limit = 100000000000ULL;

Factors primes() {
    std::vector<bool> composite(320001);
    Factors ps;
    for (U i = 2; i < composite.size(); ++i) {
        if (composite[i]) continue;
        ps.push_back(i);
        for (U j = i*i; j < composite.size(); j += i) composite[j] = true;
    }
    return ps;
}

void factor(U n, Factors &out) {
    assert(n > 0 && n <= limit);
    static const auto ps = primes();
    for (U p : ps) {
        if (p*p > n) break;
        while (n % p == 0) {
            out.push_back(p);
            n /= p;
        }
    }
    if (n > 1) out.push_back(n);
}

// Enumerate nonnegative u with u² + ab = v². Factor a and b separately
// so trial division never needs to handle their potentially huge product.
template<class Emit>
void roots(U a, U b, Emit emit) {
    Wide n = Wide(a)*b;
    if (n % 4 == 2) return;
    bool odd = n % 2;
    if (!odd) {
        for (int i = 0; i < 2; ++i) {
            if (a % 2 == 0) a /= 2;
            else b /= 2;
        }
        n /= 4;
    }
    Factors ps;
    factor(a, ps);
    factor(b, ps);
    std::sort(ps.begin(), ps.end());
    Factors ds{1};
    for (size_t i = 0; i < ps.size();) {
        size_t start = 0, end = ds.size();
        U p = ps[i];
        do {
            for (size_t j = start; j < end; ++j) {
                Wide d = Wide(ds[j])*p;
                if (d <= limit && d*d <= n) ds.push_back(U(d));
            }
            start = end;
            end = ds.size();
        } while (++i < ps.size() && ps[i] == p);
    }
    for (U d : ds) emit((n/d - d) / (odd ? 2 : 1));
}

struct Hit {
    Wide root;
    int column;
    bool operator<(const Hit &other) const {
        return root == other.root ? column < other.column : root < other.root;
    }
};

Columns common(const Columns &a, const Columns &b) {
    Columns result;
    std::set_intersection(a.begin(), a.end(), b.begin(), b.end(),
                          std::back_inserter(result));
    return result;
}

std::string decimal(Wide n) {
    std::string digits;
    do {
        digits.push_back(char('0' + n % 10));
        n /= 10;
    } while (n);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

void search(U gap) {
    Factors ys;
    roots(gap, 1, [&](Wide u) { ys.push_back(U(u)); });
    std::sort(ys.begin(), ys.end());
    int n = int(ys.size());
    U triples = 0, pairs = 0;
    for (int i = 0; i+4 < n; ++i) {
        U y = ys[i];
        std::vector<Hit> hits;
        for (int j = i+1; j < n; ++j) {
            roots(ys[j]-y, ys[j]+y, [&](Wide u) { hits.push_back({u,j}); });
        }
        std::sort(hits.begin(), hits.end());
        std::vector<Wide> rows;
        std::vector<Columns> support;
        for (size_t l = 0, r; l < hits.size(); l = r) {
            r = l+1;
            while (r < hits.size() && hits[r].root == hits[l].root) ++r;
            if (r-l < 4) continue;
            Wide u = hits[l].root;
            // Do not square a possibly 72-bit root unless it is small.
            if (u == y || (u <= limit && u*u == Wide(y)*y + gap)) continue;
            rows.push_back(u);
            support.emplace_back();
            for (size_t j = l; j < r; ++j) support.back().push_back(hits[j].column);
        }
        triples += rows.size();
        for (size_t a = 0; a < rows.size(); ++a) {
            for (size_t b = 0; b < a; ++b) {
                auto both = common(support[a], support[b]);
                if (both.size() < 4) continue;
                ++pairs;
                std::cout << "rectangle " << gap << " " << decimal(rows[a])
                          << " " << decimal(rows[b]) << " " << y;
                for (int j : both) std::cout << " " << ys[j];
                std::cout << '\n';
                for (size_t c = 0; c < b; ++c) {
                    auto all = common(both, support[c]);
                    if (all.size() < 4) continue;
                    std::cout << "WITNESS gap " << gap << " first " << y << " columns";
                    for (int j : all) std::cout << " " << ys[j];
                    std::cout << " extra roots (high:low)";
                    for (Wide u : {rows[a], rows[b], rows[c]})
                        std::cout << " " << U(u >> 64) << ":" << U(u);
                    std::cout << std::endl;
                }
            }
        }
    }
    std::cout << gap << " " << n << " " << triples << " " << pairs << std::endl;
}

int main() {
    // Cross-check the divisor generator against a direct scan on small gaps.
    for (U gap = 1; gap <= 500; ++gap) {
        Factors got, expected;
        roots(gap, 1, [&](Wide u) { got.push_back(U(u)); });
        for (U u = 0, v = 1; u <= gap; ++u) {
            while (v*v < u*u+gap) ++v;
            if (v*v == u*u+gap) expected.push_back(u);
        }
        std::sort(got.begin(), got.end());
        assert(got == expected);
    }
    std::set<U> gaps;
    for (auto line : {Factors{360,24696,39060,81480,131460},
                      Factors{360,19240,41535,51480,79560,161928},
                      Factors{1512,94248,54747,244552},
                      Factors{1512,19656,78468,110292,286104}})
        for (U x : line) for (U y : line)
            if (x > y) gaps.insert(x*x-y*y);
    for (U gap : gaps) search(gap);
}
