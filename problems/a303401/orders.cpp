// Locate primes requiring special treatment when lifting the exponent of 3.
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint64_t;
U power(U e, U m) {
    U x = 3, y = 1;
    while (e) {
        if (e % 2) y = (__uint128_t)y * x % m;
        x = (__uint128_t)x * x % m;
        e /= 2;
    }
    return y;
}

int main() {
    constexpr U limit = 100000000;
    std::vector<bool> composite(limit+1);
    U tested = 0;
    for (U p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        for (U j = p*p; j <= limit; j += p) composite[j] = true;
        if (p <= 3 || p % 4 != 3) continue;
        ++tested;
        if (power(p-1,p*p) != 1) continue;
        U order = p-1;
        for (U q = 2; q <= order; ++q)
            while (order % q == 0 && power(order/q,p) == 1) order /= q;
        std::cout << p << " order " << order << '\n';
    }
    std::cout << tested << " tested through " << limit << '\n';
}
