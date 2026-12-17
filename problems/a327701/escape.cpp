// First prime index crossing the last one-digit prime.
// The nonprime rank idea also appears in @kumagi's upstream PR #284018.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

int main() {
    constexpr int bound = 100000, limit = 500000000;
    vector<bool> prime(limit + 1, true);
    prime[0] = prime[1] = false;
    for (int i = 2; i*i <= limit; ++i)
        if (prime[i])
            for (int j = i*i; j <= limit; j += i) prime[j] = false;
    vector<int> ps, cycle, rank(bound + 1), successor(bound + 1);
    for (int i = 2; i <= limit; ++i)
        if (prime[i]) ps.push_back(i);
    for (int i = 1; i <= bound; ++i) {
        if (!prime[i]) cycle.push_back(i);
        rank[i] = int(cycle.size()) - 1;
        successor[i] = *upper_bound(ps.begin(), ps.end(), i);
    }
    for (int n = 9; n <= bound; ++n) {
        if (prime[n] || prime[n-1]) continue;
        int period = rank[n-1] + 1;
        int last = n, state = 0;
        for (auto it = upper_bound(ps.begin(), ps.end(), n); ; ++it) {
            if (it == ps.end()) {
                cerr << "Sieve exhausted at base " << n << '\n';
                return 1;
            }
            int p = *it;
            state = (state + p - last - 1) % period;
            int q = successor[cycle[state]];
            if (q > n) {
                cout << n << ' ' << p << ' ' << q << '\n';
                break;
            }
            assert(q < n);
            state = rank[q];
            last = p;
        }
    }
}
