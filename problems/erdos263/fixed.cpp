// Fixed reduced seeds 0<u/v<=1. No restarts or floating-point cutoffs.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>

using Z = mpz_class;
using Count = unsigned long long;
struct Census {
    Count low=0, high=0, unit=0, pending=0, steps=0, cancellations=0,
          reversals=0, exits=0, increases=0;
    unsigned depth=0, num=0, den=0;
};
std::array<Census,5> stats;

void visit(unsigned a, unsigned d) {
    // At most five initial scales matter for d<=100000. At n>=5,
    // A_n>=2^32, so every seed starts in the absorbing lower region.
    unsigned mask=0;
    for (unsigned j=0; j<5; ++j) {
        auto &c=stats[j];
        const Count A=1ULL<<(1u<<j);
        if (a==1) ++c.unit;
        else if (2ULL*d>=3*A*a) ++c.high;
        else if (2ULL*(d+a)<=A*a) ++c.low;
        else mask |= 1u<<j;
    }
    if (!mask) return;
    unsigned i=0;
    int sign=0;
    unsigned long r=a, s=d, m=1;
    static_assert(sizeof(unsigned long)>=8);
    // Exact fast path. s grows by at most s+2, and r<=s. Keep m*s
    // and m*g within range as well. A scale with exponent >=64
    // necessarily exceeds 2*(s_next+r_next) under these bounds.
    while (mask && i<16 && s<(1UL<<30) && m<(1UL<<30)) {
        const auto b=1+(2*s+r)/(2*r), w=b*r-s, g=std::gcd(w,b*s);
        const auto x=w/g, y=b*s/g, f=std::gcd(m*s,b), N=m*g/f;
        assert(N*f==m*g && (f*f)%g==0);
        const int next=(x>r)-(x<r);
        for (unsigned j=0; j<5; ++j) if (mask>>j&1) {
            auto &c=stats[j];
            ++c.steps;
            c.cancellations+=(g>1);
            c.exits+=(y%s!=0);
            c.increases+=(N>m);
            c.reversals+=(sign*next<0);
            if (i+1>c.depth) { c.depth=i+1; c.num=a; c.den=d; }
            unsigned exp=1u<<(j+i+1);
            if (x==1) ++c.unit;
            else if (exp>=64) ++c.low;
            else if (2*y>=3*(x<<exp)) ++c.high;
            else if (2*(y+x)<=(x<<exp)) ++c.low;
            else continue;
            mask ^= 1u<<j;
        }
        sign=next;
        r=x; s=y; m=N; ++i;
    }
    if (!mask) return;
    Z u=r, v=s, M=m;
    for (; mask; ++i) {
        if (i>=20 || mpz_sizeinbase(v.get_mpz_t(),2)>1048576) {
            for (unsigned j=0; j<5; ++j) if (mask>>j&1) ++stats[j].pending;
            return;
        }
        Z b=1+(2*v+u)/(2*u), w=b*u-v;
        Z g=gcd(w,b*v), x=w/g, y=b*v/g;
        Z f=gcd(M*v,b), N=M*g/f;
        assert(N*f==M*g && (f*f)%g==0);
        const int next=(x>u)-(x<u);
        const bool loss=(y%v!=0);
        for (unsigned j=0; j<5; ++j) if (mask>>j&1) {
            auto &c=stats[j];
            ++c.steps;
            c.cancellations+=(g>1);
            c.exits+=loss;
            c.increases+=(N>M);
            c.reversals+=(sign*next<0);
            if (i+1>c.depth) { c.depth=i+1; c.num=a; c.den=d; }
            Z Ax=x<<(1u<<(j+i+1));
            if (x==1) ++c.unit;
            else if (2*y>=3*Ax) ++c.high;
            else if (2*(y+x)<=Ax) ++c.low;
            else continue;
            mask ^= 1u<<j;
        }
        sign=next;
        swap(u,x); swap(v,y); swap(M,N);
    }
}

int main(int argc, char **argv) {
    if (argc!=4) return 2;
    const unsigned first=std::stoul(argv[1]), last=std::stoul(argv[2]), stride=std::stoul(argv[3]);
    if (!first || first>last || last>100000 || !stride || stride>100000) return 2;
    Count seeds=0, pending=0;
    for (unsigned d=first; d<=last; d+=stride)
        for (unsigned a=1; a<=d; ++a) if (std::gcd(a,d)==1) {
            visit(a,d); ++seeds;
        }
    std::cout<<"seeds "<<seeds<<"\nn low high unit pending steps g>1 powerLost Mup reversals max witness\n";
    for (unsigned j=0; j<5; ++j) {
        auto c=stats[j];
        assert(c.low+c.high+c.unit+c.pending==seeds);
        pending+=c.pending;
        std::cout<<j<<' '<<c.low<<' '<<c.high<<' '<<c.unit<<' '<<c.pending<<' '
                 <<c.steps<<' '<<c.cancellations<<' '<<c.exits<<' '<<c.increases<<' '
                 <<c.reversals<<' '<<c.depth<<' '<<c.num<<'/'<<c.den<<'\n';
    }
    return pending ? 1 : 0;
}
