// Look for roots of the form c[i+j*p] = A*u^j + B*(s/u)^j + C,
// where u>1 is a quadratic unit with norm s and trace T.
#include <cmath>
#include <cstdint>
#include <iostream>

using I = std::int64_t;
constexpr int period = 16;
constexpr I limit = 10000000;
constexpr I cutoff = 2000000000;
I root(I x) {
    I c = std::sqrt(double(x));
    while (c*c < x) ++c;
    while (c && (c-1)*(c-1) >= x) --c;
    return c;
}

int main() {
    I c[6*period], survivors[4] = {}, truncated = 0;
    for (I seed = 1; seed <= limit; ++seed) {
        I x = seed;
        int n = 0;
        while (x && n < 6*period) {
            I a = root(x);
            if (a > cutoff) { ++truncated; break; }
            c[n++] = a;
            x = a*(a*a-x);
        }
        for (int p = 1; 4*p <= n; ++p) {
            I a = c[p]-c[0], b = c[2*p]-c[p], d = c[3*p]-c[2*p];
            if (a <= 0 || b <= a || d <= b) continue;
            for (I s : {-1,1}) {
                if ((d+s*a)%b) continue;
                I T = (d+s*a)/b;
                if (T < 2+s) continue;
                int i = 1;
                while (i+3*p < n && c[i+3*p]-c[i+2*p] ==
                       T*(c[i+2*p]-c[i+p])-s*(c[i+p]-c[i])) ++i;
                for (int j=0; j<4; ++j)
                    if (i >= (j ? j*p : 1)) ++survivors[j];
                if (i >= 3*p)
                    std::cout << "candidate " << seed << " p=" << p << " s=" << s << " T=" << T << '\n';
            }
        }
    }
    std::cout << "cutoff hits " << truncated << "\nfirst test, 1, 2, 3 blocks:";
    for (auto k : survivors) std::cout << ' ' << k;
    std::cout << '\n';
}
