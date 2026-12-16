// g++ -std=c++20 -O3 search.cpp -o search
#include <cmath>
#include <cstdint>
#include <iostream>
using U = __uint128_t;
using I = __int128_t;
using W = uint64_t;

// Return floor(a*b / 2^128), for inputs whose product fits 192 bits.
inline W high(U a, U b) {
    U m = U(W(a)) * W(b);
    U t = U(W(a)) * (b >> 64) + (m >> 64);
    U r = (a >> 64) * W(b) + W(t);
    return W((a >> 64) * (b >> 64) + (t >> 64) + (r >> 64));
}

int main() {
    U best = ~U(0);
    for (W x = W(1) << 30; x; --x) {
        W x2 = x * x;
        U x4 = U(x2) * x2;
        U lo = x4 * x;
        // Floating point only proposes a candidate. Correct its low bits
        // using the signed residual, then certify it in integer arithmetic.
        U y = U(std::sqrt((long double)x) * x2);
        I delta = I(lo - y*y);
        y += I(std::floor((long double)delta / (2 * (long double)y))) + 1;
        if (I(y*y - lo) <= 0) ++y;
        if (y*y - lo >= 2*y) --y;
        U gap = y*y - lo;
        if (!gap || gap >= 2*y || high(y,y) != high(x4,x) + (lo + gap < lo)) {
            std::cerr << "invalid bracket at " << x << '\n';
            return 1;
        }
        if (gap < best) {
            best = gap;
            if (best <= UINT64_MAX) std::cout << x << ' ' << W(gap) << '\n';
        }
    }
}
