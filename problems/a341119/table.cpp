#include <algorithm>
#include <bit>
#include <array>
#include <charconv>
#include <string>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using U = uint64_t;
using Wide = __uint128_t;

// All tested numbers are below 2^57, much less than psi_12 in
// Sorenson and Webster, Theorem 1.1 (arXiv 1509.00864).
bool prime(U n) {
    if (n >= (U(1)<<57)) throw std::invalid_argument("outside test range");
    if (n < 2) return false;
    constexpr int bases[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (U a : bases) if (n % a == 0) return n == a;
    unsigned s = std::countr_zero(n - 1);
    U m = (n - 1) >> s;
    auto mul = [n](U x, U y) { return U(Wide(x) * y % n); };
    for (U a : bases) {
        U x = 1;
        for (U i = m; i; i >>= 1, a = mul(a,a)) if (i & 1) x = mul(x,a);
        if (x == 1 || x == n - 1) continue;
        for (unsigned j = 1; j < s && x != n - 1; j++) x = mul(x,x);
        if (x != n - 1) return false;
    }
    return true;
}

constexpr int P[] = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131};
struct Stats {
    U size = 0, hits = 0, edges = 0, divisors = 0;
};
class Sieve {
    std::unordered_map<U,uint32_t> vals;
    std::vector<U> ds;
    Stats totals;
    void insert(U d) {
        if (!vals.try_emplace(d,0).second) return;
        ds.push_back(d);
        for (int p : P) if (d % p == 0) {
            totals.edges++;
            insert(d/p);
        }
    }
public:
    void add(U n) {
        if (n <= 3) return;
        if (n % 2) throw std::invalid_argument("not even");
        U m = n/2, tau = 1;
        for (int p : P) {
            int e = 0;
            while (m%p == 0) { m/=p; ++e; }
            tau *= e+1;
        }
        if (m != 1) throw std::invalid_argument("not 131-smooth");
        totals.divisors += tau;
        insert(n/2);
    }
    void calculate() {
        if (ds.size() > UINT32_MAX) throw std::overflow_error("divisor set too large");
        std::sort(ds.begin(), ds.end());
        for (U d : ds) {
            ++totals.size;
            bool hit = prime(2*d-1);
            if (hit) ++totals.hits;
            vals.at(d) = hit;
        }
        std::cerr << "slots " << totals.size << " hits " << totals.hits
                  << " raw " << totals.divisors << " additions " << totals.edges << "\n";
        // Process a dimension at a time in increasing order of d.
        // Every d/p is already updated, including all lower powers of p.
        for (int p : P)
            for (U d : ds) if (d%p == 0)
                vals.at(d) += vals.at(d/p);
    }
    // Every integer here is a divisor of a proposed table entry.
    // Other integers might give an even smaller representative.
    void check_closure(const std::vector<U>& input) const {
        U equal = 0, compared = 0;
        for (auto d : ds) {
            U n = 2*d;
            auto k = count(n);
            if (k >= input.size()) continue;
            ++compared;
            if (n < input[k])
                throw std::runtime_error("smaller representative at "+std::to_string(k));
            equal += n == input[k];
        }
        std::cout << compared << " even candidates tested, " << equal
                  << " table minima attained inside this restricted set\n";
    }
    unsigned count(U n) const {
        return (n % 3 == 0) + (n % 2 ? 0 : vals.at(n/2));
    }
};

int main() try {
    std::vector<U> input;
    Sieve s;
    for (std::string line; std::getline(std::cin, line);) {
        U n = 0;
        auto last = line.data() + line.size();
        auto [end, err] = std::from_chars(line.data(), last, n);
        if (err != std::errc{} || end != last) throw std::invalid_argument("format");
        if (n == 0 || n >= (U(1)<<57)) throw std::invalid_argument("out of range");
        if (input.size() >= 10001) throw std::invalid_argument("extra row");
        s.add(n);
        input.push_back(n);
    }
    if (input.size() != 10001 || !std::cin.eof()) throw std::invalid_argument("bad input");
    s.calculate();
    U records=0;
    for (unsigned i=0; i<input.size();++i) {
        auto n=input[i]; auto c=s.count(n);
        if (c!=i || (i==0 && n!=1) || (i==1 && n!=3) || (i>=2 && Wide(n)>Wide(16)*i*i*i*i))
            throw std::runtime_error("row "+std::to_string(i)+" failed");
        for (int p : P) if (n%p == 0) {
            if (s.count(n/p)>=i)
                throw std::runtime_error("improvable at "+std::to_string(i));
            ++records;
        }
    }
    s.check_closure(input);
    std::cout << input.size() << " rows verified and " << records
              << " prime-quotient comparisons passed\n";
} catch (const std::exception& e) {
    std::cerr << "invalid table: " << e.what() << '\n';
    return 1;
}
