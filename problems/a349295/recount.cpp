// Recompute the fixed labelled counts used in Burnside inversion for A349295.
// Compare with section 8 of @PythonProgrammer77's December 28 manuscript.
// Eliminate the length of the transposed edge in the first case, and the
// second common cross length in the double-transposition case.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>

using I = std::int64_t;
constexpr int N = 1000;
using Histogram = std::array<I, N+2>;

static I root(I x) {
    assert(x >= 0 && x < (I(1)<<43));
    I h = static_cast<I>(std::sqrt(static_cast<double>(x)));
    while (h*h > x) --h;
    while ((h+1)*(h+1) <= x) ++h;
    return h;
}

// Add one tuple for each integer length from lo to hi. The other
// lengths have maximum m. Use a second array for a range of diameters.
struct Shells {
    Histogram at{}, tail{};

    void put(int m, I lo, I hi, I weight) {
        hi = std::min<I>(N, hi);
        lo = std::max<I>(1, lo);
        if (hi < lo) return;
        if (lo <= m) at[m] += weight * (std::min<I>(m, hi)-lo+1);
        if (m < hi) {
            tail[std::max<I>(m+1,lo)] += weight;
            tail[hi+1] -= weight;
        }
    }

    void merge(Histogram& h) const {
        I carried = 0;
        for (int n=1; n<=N; ++n) {
            carried += tail[n];
            h[n] += carried + at[n];
        }
        assert(carried + tail[N+1] == 0);
    }
};

int main() {
    Histogram single{}, paired{}, triple{}, quadruple{};
    #pragma omp parallel
    {
        Shells first, second;
        #pragma omp for schedule(dynamic)
        for (I i=1; i<=N; ++i) {
            for (I j=i; j<=N; ++j) {
                I weight = 1 + (i != j);
                // Fix c=i, d=j, then b. The available edge a satisfies
                // b²a² < 4b²c² - (b²+c²-d²)², four times b² times altitude².
                for (I b=j-i+1; b<=N && b<i+j; ++b) {
                    I v = b*b + i*i - j*j;
                    I top = 4*b*b*i*i - v*v;
                    assert(top > 0);
                    first.put(std::max(b,j), 1, root(top-1)/b, weight);
                }
                // Fix a=i, b=j and c. Eliminate d using the midpoint
                // distance test and nonparallelism of the two edge vectors.
                for (I c=1; c<=N; ++c) {
                    I lower = std::max<I>({0, c*c-i*j, (i*i+j*j)/2-c*c});
                    I upper = c*c+i*j;
                    if (lower+1 < upper) {
                        second.put(std::max(c,j), 1+root(lower),
                                   root(upper-1), weight);
                    }
                }
            }
        }
        #pragma omp critical
        {
            first.merge(single);
            second.merge(paired);
        }
    }
    for (I c=1; c<=N; ++c) {
        for (I a=1; a<=N; ++a) {
            if (3*a*a > c*c) ++triple[std::max(a,c)];
            if (2*c*c > a*a) ++quadruple[std::max(a,c)];
        }
    }
    for (int n=1; n<=N; ++n) {
        std::cout << n << " " << single[n] << " " << paired[n] << " "
                  << triple[n] << " " << quadruple[n] << "\n";
    }
}
