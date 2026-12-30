// Verify distinct prime representatives in complete prime gaps.
// Integer arithmetic only. Run without arguments for Laishram and Shorey's range.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using I = std::uint32_t;
constexpr I block = 1u << 21;
constexpr U endpoint = 19236701651ULL;
constexpr I cutoff = 512;

static void require(bool test, const std::string& reason) {
    if (!test) throw std::runtime_error(reason);
}

struct Checker {
    std::vector<I> primes;
    std::vector<std::vector<I>> small;
    std::vector<unsigned char> composite;
    std::vector<U> pending;
    U penultimate = 0, limit, before = 2, count = 1, widest = 0, where = 0;
    U smooth = 0, smooth_in_gaps = 0, multiple = 0, max_small = 0;
    U composite_count = 0, gap_count = 0, rematches = 0;
    std::array<int, cutoff + 1> owner{};
    std::array<int, cutoff + 1> seen{};
    std::array<int, cutoff + 1> pick{};
    std::vector<std::vector<I>> options;

    explicit Checker(U n) : small(n / block + 1), composite(block / 2), limit(n) {
        // Trial division for the sieving primes and the smoothness basis.
        for (I a = 2; U(a)*a <= limit || a <= cutoff; ++a) {
            bool prime = true;
            for (auto p : primes) {
                if (U(p)*p > a) break;
                if (a%p == 0) { prime = false; break; }
            }
            if (prime) primes.push_back(a);
        }
    }

    // Every integer with no prime factor exceeding cutoff has exactly one
    // nondecreasing list of prime factors. Include 1 and small primes here.
    void products(U value, size_t start) {
        small[value/block].push_back(I(value%block));
        ++smooth;
        U bound = limit/value;
        for (auto j = start; j < primes.size(); ++j) {
            I p = primes[j];
            if (p > cutoff || p > bound) break;
            products(value*p, j);
        }
    }

    bool assign(int index, int mark) {
        for (I p : options[index]) {
            if (seen[p] == mark) continue;
            seen[p] = mark;
            if (owner[p] == -1 || assign(owner[p], mark)) {
                if (owner[p] != -1) ++rematches;
                owner[p] = index;
                pick[index] = int(p);
                return true;
            }
        }
        return false;
    }

    void matching() {
        // Each candidate is a genuine prime divisor. A failed augmenting
        // search aborts verification and never certifies a counterexample.
        options.clear();
        owner.fill(-1);
        seen.fill(-1);
        for (U v : pending) {
            options.emplace_back();
            U left = v;
            for (I p : primes) {
                if (p > cutoff || left == 1) break;
                if (left%p) continue;
                options.back().push_back(p);
                do { left /= p; } while (left%p == 0);
            }
            if (left != 1) throw std::runtime_error("incorrect smooth number");
        }
        auto n = int(pending.size());
        for (int j = 0; j < n; ++j) {
            if (options[j].empty() || !assign(j,j))
                throw std::runtime_error("matching failed after " + std::to_string(before));
        }
        for (int j = 0; j < n; ++j) {
            int p = pick[j];
            if (p < 2 || p > int(cutoff) || owner[p] != j || pending[j]%p != 0 ||
                !std::binary_search(primes.begin(), primes.end(), I(p)))
                throw std::runtime_error("invalid representative");
        }
    }

    void close_gap(U next) {
        if (next <= before || next-before-1 > cutoff)
            throw std::runtime_error("gap beyond cutoff between " + std::to_string(before) + " and " + std::to_string(next));
        if (next-before > widest) { widest = next-before; where = before; }
        composite_count += next-before-1;
        gap_count += next-before > 1;
        smooth_in_gaps += pending.size();
        max_small = std::max(max_small, U(pending.size()));
        if (pending.size() >= 2) { ++multiple; matching(); }
        pending.clear();
        penultimate = before;
        before = next;
        ++count;
    }

    void run() {
        products(1,0);
        for (U low = 0; low <= limit; low += block) {
            U high = std::min(low + block,limit+1);
            auto& data = small[low/block];
            std::sort(data.begin(),data.end());
            require(std::adjacent_find(data.begin(),data.end()) == data.end(), "duplicate product");
            // Only odd integers are stored. Index i represents low+2*i+1.
            I size = I((high-low)/2);
            std::fill_n(composite.begin(),size,0);
            for (I p : primes) {
                if (p == 2) continue;
                if (U(p)*p >= high) break;
                U first = std::max(U(p)*p,((low+p-1)/p)*p);
                if (first%2 == 0) first += p;
                for (I i = I((first-low)/2); i < size; i += p) composite[i] = 1;
            }
            auto at = data.begin();
            for (I i = 0; i < size; ++i) {
                if (composite[i]) continue;
                U next = low + 2*i + 1;
                if (next == 1) continue;
                while (at != data.end() && low + *at < next) {
                    U value = low + *at++;
                    if (value > before) pending.push_back(value);
                }
                close_gap(next);
            }
            for (; at != data.end(); ++at) {
                U value = low + *at;
                if (value > before) pending.push_back(value);
            }
            std::vector<I>().swap(data);
        }
        require(before == limit, "right endpoint must be prime");
        require(composite_count + count + 1 == limit, "incomplete range");
        auto last = std::upper_bound(primes.begin(),primes.end(),std::min<U>(cutoff,limit));
        require(smooth_in_gaps + 1 + U(last-primes.begin()) == smooth, "lost smooth integer");
        if (limit == endpoint) {
            require(count == 850000001 && penultimate == 19236701629ULL, "wrong final prime index");
        }
        std::cout << "penultimate " << penultimate << " last_prime " << before << " prime_count " << count
                  << " nonempty_gaps " << gap_count << " composites " << composite_count << '\n'
                  << "max_gap " << widest << " after " << where
                  << " smooth_composites " << smooth_in_gaps << " max_in_gap " << max_small << '\n'
                  << "multiple " << multiple << " reassignments " << rematches << '\n';
    }
};

int main(int argc, char **argv) {
    try {
        require(argc <= 2,"usage: check [last-prime]");
        U limit = argc == 1 ? endpoint : std::stoull(argv[1]);
        require(3 <= limit && limit <= endpoint, "endpoint out of bounds");
        Checker(limit).run();
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
