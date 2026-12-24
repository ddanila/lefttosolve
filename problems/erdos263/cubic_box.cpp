// Stream one representative per translation class passing resultant support.
// Compile with -std=c++17 -O2. Bounds keep all intermediate products in int64.
#include <cstdlib>
#include <iostream>
#include <numeric>
using I = long long;

I invariant(I a, I b, I c, I d) {
    return a*a*a*a+6*c*a*a*a+(-2*b*b+9*c*c+27*d*d)*a*a
        +(-6*c*b*b-18*d*c*b+4*c*c*c)*a+b*b*b*b+4*d*b*b*b-c*c*b*b;
}

bool first(I a, I b, I c, I d, I n) {
    for (I t=-1; b+3*a*t>=-n; --t)
        if (std::abs(c+t*(2*b+3*a*t))<=n &&
            std::abs(d+t*(c+t*(b+t*a)))<=n) return false;
    return true;
}

int main(int argc, char **argv) {
    I n = argc==2 ? std::atoi(argv[1]) : 0;
    if (n<1 || n>100) return 2;
    I primitive=0, supported=0, reps=0;
    for (I a=1; a<=n; ++a) for (I b=-n; b<=n; ++b) {
        I ab=std::gcd(a,b);
        for (I c=-n; c<=n; ++c) {
            I abc=std::gcd(ab,c);
            for (I d=-n; d<=n; ++d) {
                if (std::gcd(abc,d)!=1) continue;
                ++primitive;
                I r=std::abs(invariant(a,b,c,d));
                if (!r) continue; // two roots differ by one, hence reducible
                for (I g; (g=std::gcd(r,6*ab))>1;) r/=g;
                if (r!=1) continue;
                ++supported;
                if (!first(a,b,c,d,n)) continue;
                ++reps;
                std::cout << '[' << a << ',' << b << ',' << c << ',' << d << "]\n";
            }
        }
    }
    std::cerr << n << " primitive " << primitive << " supported " << supported
              << " representatives " << reps << '\n';
}
