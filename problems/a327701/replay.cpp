// Independent replay using the original one-step recurrence.
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

int main() {
    constexpr int limit = 40000000, bound = 100000;
    vector<unsigned char> prime(limit + 1, 1);
    prime[0] = prime[1] = 0;
    for (int i = 2; i*i <= limit; ++i)
        if (prime[i])
            for (int j = i*i; j <= limit; j += i) prime[j] = 0;
    vector<int> step[2];
    for (int t = 0; t < 2; ++t)
        for (int x = 0; x <= bound; ++x) {
            int y = max(x + 1, 2);
            while (prime[y] != t) ++y;
            step[t].push_back(y);
        }
    int base, index, crossing, count = 0;
    for (int n = 9; n <= bound; ++n) {
        if (prime[n] || prime[n-1]) continue;
        if (!(cin >> base >> index >> crossing)) return 1;
        assert(base == n && n < index && index <= limit);
        int x = 1;
        for (int k = 2; k <= index; ++k) {
            int y = step[prime[k]][x];
            if (k == index) {
                assert(prime[k] && y == crossing && n < y && y < 2*n);
            } else {
                assert(y <= n);
                x = y == n ? 1 : y;
            }
        }
        ++count;
    }
    assert(!(cin >> base));
    cout << count << " first crossings verified\n";
}
