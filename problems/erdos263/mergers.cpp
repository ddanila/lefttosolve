// Reachable normalized states on nonzero phases of a clean constant-rise run.
// Input bound 100000 keeps all products below 10^15.
#include <cstdint>
#include <iostream>
#include <vector>

static int suffix(int p) {
    std::vector<int> inv(p), seen(p), states, next;
    inv[1] = 1;
    for (int i = 2; i < p; ++i)
        inv[i] = p - int(int64_t(p/i)*inv[p%i] % p);
    for (int w = 1; w < p; ++w) states.push_back(w);
    int last = 0;
    for (int i = 1; i < p; ++i) {
        next.clear();
        for (int w : states) {
            if (i > 1 && w == p-i) last = i;
            int y = int(int64_t(w)*(w+i+1)*inv[i] % p);
            if (y && seen[y] != i) {
                next.push_back(y);
                seen[y] = i;
            }
        }
        next.swap(states);
    }
    return p-1-last;
}

int main() {
    std::vector<bool> composite(100001);
    for (int p = 2; p <= 100000; ++p) {
        if (composite[p]) continue;
        for (int i = p+p; i <= 100000; i += p) composite[i] = true;
        if (p >= 5) std::cout << p << ' ' << suffix(p) << '\n';
    }
}
