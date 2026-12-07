#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using I64 = int64_t;

I64 integer_sqrt(I64 n) {
    I64 r = std::sqrt(static_cast<long double>(n));
    while ((r + 1) * (r + 1) <= n) ++r;
    while (r * r > n) --r;
    return r;
}

int main() {
    constexpr I64 low = 10'001, high = 30'071'232'849LL;
    constexpr I64 upper_branch_start = 29'155'558'370LL;
    constexpr int mod=64*3*5*7;
    // A coordinate may change sign under Gaussian units. Allow either sign.
    const std::array<int,5> moduli{mod,11,13,17,19};
    std::array<std::vector<bool>,5> squares;
    for (size_t j=0;j<moduli.size();++j) {
        int p=moduli[j];
        squares[j].resize(p);
        for (int a=0;a<p;++a) {
            int v=a*a%p;
            squares[j][v]=squares[j][(p-v)%p]=true;
        }
    }
    const auto both_squares_mod=[&](I64 real,I64 imag) {
        for (size_t j=0;j<moduli.size();++j) {
            int p=moduli[j];
            if (!squares[j][std::abs(real%p)] || !squares[j][std::abs(imag%p)])
                return false;
        }
        return true;
    };
    I64 pairs = 0, residues = 0, hits = 0, upper_hits = 0;
    for (I64 r=integer_sqrt((low-1)/2)+1;r*r<=high;++r) {
        const I64 rr=r*r;
        const I64 start=rr>=low?0:integer_sqrt(low-rr-1)+1;
        const I64 end=std::min(r,integer_sqrt(high-rr));
        for (I64 s=start;s<=end;++s) {
            const I64 ss=s*s;
            if ((rr+ss)%16!=1) continue;
            ++pairs;
            // Coordinates of (r + i*s)^3. Multiply by (16 ± 9*i)^2.
            I64 real=r*(rr-3*ss);
            I64 imag=s*(3*rr-ss);
            for (int sign:{-1,1}) {
                const I64 a=175*real-sign*288*imag;
                const I64 b=175*imag+sign*288*real;
                if (!both_squares_mod(a,b)) continue;
                ++residues;
                const I64 x=integer_sqrt(std::abs(a)), y=integer_sqrt(std::abs(b));
                if (x*x==std::abs(a) && y*y==std::abs(b)) {
                    ++hits;
                    upper_hits += rr + ss >= upper_branch_start;
                    if (std::gcd(x, y) == 1) {
                        std::cerr << "Primitive candidate at b = " << rr + ss << '\n';
                        return 1;
                    }
                    std::cout << rr+ss << ' ' << x << ' ' << y << '\n';
                }
            }
        }
    }
    std::cout << "pairs " << pairs << ", passed modular filters " << residues << ", square hits " << hits
              << ", upper-branch hits " << upper_hits << '\n';
}
