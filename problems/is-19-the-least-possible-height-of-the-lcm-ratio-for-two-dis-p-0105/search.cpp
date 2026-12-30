// Independent implementation of the bounded part of Jiazhou Li, iis:2612.01869,
// Sections 1 and 2. See README.md for the two covering arguments.
#include <gmpxx.h>
#include <algorithm>
#include <stdexcept>
#include <cassert>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

using Z = mpz_class;
using Ratio = std::pair<int,int>;
using Word = unsigned long;
static_assert(std::numeric_limits<Word>::digits >= 64);
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif

constexpr Word mod = 1000000007;
constexpr Word alt = 1000000009;
constexpr Word limit = 1'000'000'000'000;  // A larger partial quotient causes a hard failure.
static_assert(limit < (1UL << 50));

Z prod(const Z &x) { return x * (x*x-1) * (x*x-4); }

std::vector<Ratio> ratios(int cap) {
    const int d[] = {2,4,6,8,12,24};
    std::set<Ratio> q;
    for (int a=1; a<=cap; ++a) for (int b=1; b<=cap; ++b)
    for (int u : d) for (int v : d) {
        const int x=a*u, y=b*v, g=std::gcd(x,y);
        if (x>y) q.emplace(x/g,y/g);
    }
    assert(q.size()==(cap==18?454:580));
    const auto removed=q.erase({32,1});
    assert(removed==1);
    return {q.begin(), q.end()};
}

Z power5(const Z &a) { Z x; mpz_pow_ui(x.get_mpz_t(), a.get_mpz_t(), 5); return x; }

template<Word p> Word polynomial(Word x) {
    // All products are below (p+1)^2 < 2^61.
    Word sq=x*x%p;
    return (((sq+p-1)%p)*((sq+p-4)%p)%p)*x%p;
}

struct Scan {
    int a, b;
    Z B;
    std::set<std::pair<Z,Z>> hits;
    Word passes=0, windows=0, candidates=0, largest=0, maxScale=0;

    Scan(int num, int den, int bits) : a(num), b(den), B(Z(1)<<bits) {}
    void check(const Z &x, const Z &y) {
        if (y<4 || y>B || x<=y) return;
        if (b*prod(x)==a*prod(y)) hits.emplace(x,y);
    }

    // The second scan uses denominator s <= Y < t, the first 2s <= 3Y < 2t.
    template<bool second> void search() {
        for (int y=4; y<16; ++y)
            for (int x=y+1; x<3*y; ++x) check(x,y);
        // Upper rational endpoint: independently change the precision.
        const Z Q=(second?8192:4096)*B*B;
        const Z A=a*power5(Q);
        Z z=A/b, h;
        mpz_root(h.get_mpz_t(), z.get_mpz_t(), 5);
        h += mpz_even_p(h.get_mpz_t())?1:2;
        assert(b*power5(h-2)<=A && A<b*power5(h) && h<3*Q);
        const int C = second ? 3 :
            (a*3125<=b*32768 ? 1 : (a*32768<=b*2476099 ? 2 : 3));
        constexpr Word p=second?alt:mod;

        Z v=1, w=0, r=h/Q, s=1, e=Q, d=h%Q;
        Word vr=1, wr=0, rr=r.get_ui(), sr=1;
        int sign=1;
        const Z end=second ? B : Z(3*B/2);
        while (s<=end) {
            assert(d>0);
            if ((windows & 1023)==0) {
                assert(mpz_fdiv_ui(r.get_mpz_t(),p)==rr && mpz_fdiv_ui(s.get_mpz_t(),p)==sr);
                assert(mpz_fdiv_ui(v.get_mpz_t(),p)==vr && mpz_fdiv_ui(w.get_mpz_t(),p)==wr);
            }
            ++windows;
            Z quotient, rest;
            mpz_fdiv_qr(quotient.get_mpz_t(), rest.get_mpz_t(), e.get_mpz_t(), d.get_mpz_t());
            assert(quotient>0 && quotient<=limit);
            Word k=quotient.get_ui();
            largest=std::max(largest,k);
            // Emit a superset. No coprimality or spacing filter on X,Y.
            auto test = [&](long m,int j) {
                ++candidates;
                // m >= -4, 0 <= j <= 5 and |m| <= limit. Both sums are safe.
                const Word n=m<0?Word(long(p)+m):Word(m)%p;
                auto coord=[=](Word r0,Word v0) {
                    return (n*r0+Word(j)*(sign==1?p-v0:v0))%p;
                };
                if (b*polynomial<p>(coord(rr,vr))%p != a*polynomial<p>(coord(sr,wr))%p)
                    return;
                ++passes;
                check(m*r-sign*j*v,m*s-sign*j*w);
            };
            if (sign==1) {
                // In the first scan m^2<C(k+2), in the second m^2<3(k+2).
                const Word top=C*(k+2);
                for (Word m=1; m*m<top; ++m) {
                    maxScale=std::max(maxScale,m);
                    test(long(m),0);
                }
            }
            if (!second) {
                const int last=sign==1 ? (3*C-1)/2 : (9*C+3)/6;
                for (int j=1; j<=last; ++j) {
                    int low=sign==1 ? 1 : 1-j;
                    int high=sign==1 ? j+(C-1)/j : (3*C-1)/(3*j-2);
                    for (int m=low; m<=high; ++m) test(m,j);
                }
            } else {
                // For s<=Y<t, j in 1..3. The j=1, sign=-1 case
                // has two short intervals, one at each endpoint.
                for (int j=1; j<=3; ++j) {
                    if (sign==1) {
                        for (int m=1; m<=j+2/j; ++m) test(m,j);
                    } else if (j>1) {
                        for (int m=1-j; m<=2/(j-1); ++m) test(m,j);
                    } else {
                        // Y = m*s+w < k*s+w = t, so 0<=m<k.
                        // 1 < Y/t + 3s/Y, hence either m<6 or k-m<6.
                        for (Word m=0; m<std::min(k,6UL); ++m) test(long(m),1);
                        for (Word u=1; u<6 && u+6<=k; ++u) test(long(k-u),1);
                    }
                }
            }
            v+=k*r; w+=k*s;
            std::swap(v,r); std::swap(w,s);
            vr=(vr+k%p*rr)%p; wr=(wr+k%p*sr)%p;
            std::swap(vr,rr); std::swap(wr,sr);
            sign=-sign;
            e.swap(d); d.swap(rest);
        }
        assert(s>end);
        assert(s*v-r*w==sign);
        assert(s*h-r*Q==sign*d);
    }
};

int main(int argc, char **argv) {
    if (argc!=4) return 2;
    const int bits=std::stoi(argv[1]);
    const int method=std::stoi(argv[2]);
    const int cap=std::stoi(argv[3]);
    assert(cap==18 || cap==19);
    assert(bits>=4 && bits<=150000 && (method==1 || method==2));
    std::vector<Scan> tasks;
    for (auto [a,b]:ratios(cap)) tasks.emplace_back(a,b,bits);
    #pragma omp parallel for schedule(dynamic) num_threads(4)
    for (int i=0; i<int(tasks.size()); ++i) {
        if (method==1) tasks[i].search<false>();
        else tasks[i].search<true>();
    }
    Word total=0, passes=0, windows=0, candidates=0, largest=0, scale=0;
    for (const Scan& o:tasks) {
        total+=o.hits.size(); passes+=o.passes; windows+=o.windows; candidates+=o.candidates;
        largest=std::max(largest,o.largest); scale=std::max(scale,o.maxScale);
        for (const auto& [x,y]:o.hits)
            std::cout << o.a << ' ' << o.b << ' ' << x << ' ' << y << '\n';
    }
    std::cerr << "bits=" << bits << " cap=" << cap << " method=" << method << " ratios=" << tasks.size()
              << " hits=" << total << " windows=" << windows << " candidates=" << candidates
              << " passes=" << passes << " max_k=" << largest << " max_scale=" << scale << '\n';
}
