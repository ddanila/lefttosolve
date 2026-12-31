// Exact Landau function on 1..1,000,000 using one choice per prime.
// Compile with -O3 -std=c++17 -lgmpxx -lgmp and leave assertions enabled.
#include <gmpxx.h>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error Assertions are required.
#endif

using namespace std;

int main() {
    constexpr int n = 1'000'000, k = 8'001;
    vector<bool> prime(k, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p * p < k; ++p) {
        if (prime[p])
            for (int j = p * p; j < k; j += p) prime[j] = false;
    }

    vector<mpz_class> best(n + 1, 1);
    vector<int> last(n + 1, 1);
    mpz_class candidate;
    uint64_t comparisons = 0;
    for (int p = 2; p < k; ++p) {
        if (!prime[p]) continue;
        // Descending budgets keep every smaller entry at the previous stage.
        vector<int> powers;
        for (int64_t q = p; q <= n; q *= p) powers.push_back(static_cast<int>(q));
        for (int m = n; m >= p; --m) {
            for (int q : powers) {
                if (q > m) break;
                ++comparisons;
                mpz_mul_ui(candidate.get_mpz_t(), best[m-q].get_mpz_t(), q);
                if (candidate > best[m]) {
                    best[m].swap(candidate);
                    last[m] = p;
                }
            }
        }
    }

    // Uniform certificate excluding *every* larger prime and power.
    // best[m] >= 2k best[m-k] implies best[m] > q best[m-q] for all q >= k.
    for (int m = 1; m <= n; ++m) {
        assert(best[m-1] <= best[m]);
        assert(mpz_divisible_ui_p(best[m].get_mpz_t(), last[m]));
        if (m >= k) {
            mpz_mul_ui(candidate.get_mpz_t(), best[m-k].get_mpz_t(), 2*k);
            assert(best[m] >= candidate);
        }
    }
    mpz_class witness = 1;
    int sum = 0;
    for (int q : {8,9,5,7,11,13,17,19,23,29,31,43}) {
        witness *= q;
        sum += q;
    }
    assert(sum == 215 && witness == best[215] && last[215] == 43);
    cerr << "g(215) = " << witness << " comparisons " << comparisons << '\n';
    cerr << "g(1000000) bits " << mpz_sizeinbase(best[n].get_mpz_t(), 2)
         << " largest prime " << last[n] << '\n';
    for (int m = 1; m <= n; ++m) cout << m << ' ' << last[m] << '\n';
    cout.flush();
    assert(cout.good());
}
