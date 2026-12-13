// Exclude blocks of eight positive integers, each divisible by a prime
// fourth power. See README.md for coverage.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U = unsigned __int128;
using I = __int128;
using u64 = std::uint64_t;
constexpr U bound = U(1562970672840810344ULL)*10000 + 1368;
constexpr U ceiling = bound+7;
constexpr U fourth(U p) { return p*p*p*p; }
constexpr int limit = 355000;
static_assert(fourth(limit) > ceiling && fourth(24000) < (U(1)<<64));
static_assert(fourth(24000)*fourth(24000) < (U(1)<<124));

std::string decimal(U n) {
    return n < 10 ? std::to_string(int(n)) : decimal(n/10) + char('0'+n%10);
}

// Conservative prefilter. If (x+7)%m <= 14, multiplying x+7 by
// ceil(2^128/m) modulo 2^128 gives at most 14*scale + top+7.
struct Mod {
    U m, scale, threshold;
    explicit Mod(U modulus) : m(modulus), scale(~U(0)/m+1),
        threshold(14*scale+ceiling+7) {}
    bool near(U x) const {
#ifndef DIRECT_REMAINDERS
        if ((x+7)*scale > threshold) return false;
#endif
        return (x+7)%m <= 14;
    }
};

u64 inverse(u64 a, u64 b) {
    I u=0, v=1;
    u64 c=b, d=a%b;
    while (d) {
        I next = u-I(c/d)*v;
        u=v; v=next;
        u64 r=c%d;
        c=d; d=r;
    }
    assert(c==1);
    u64 value = u<0 ? u+b : u;
    assert(U(a)*value%b==1);
    return value;
}

struct Search {
    U X = bound;
    U top = X+7;
    std::vector<Mod> mods;
    int small=0, medium=0;
    u64 leaves=0, pairs=0, nearby=0, huge=0, adjacent=0, checked=0;
    std::vector<U> hits;

    Search(int s, int t) {
        assert(2<s && s<t && t<=24000);
        for (int p=2;p<limit;++p) {
            bool prime=true;
            for (int i=2;i*i<=p;++i)
                if (p%i==0) {prime=false; break;}
            if (!prime) continue;
            mods.emplace_back(fourth(p));
            small+=p<=s;
            medium+=p<=t;
        }
    }

    Search(U end, const std::vector<unsigned>& toy, int s, int t)
        : X(end), top(end+7), small(s), medium(t) {
        for (auto m:toy) mods.emplace_back(m);
    }

    bool many(U x, int end, int want) const {
        for (int i=0;i<end;++i)
            if (mods[i].near(x) && --want==0) return true;
        return false;
    }

    void verify(U start) {
        if (start==0 || start>X) return;
        ++checked;
        for (int i=0;i<8;++i) {
            U n=start+i;
            bool found=false;
            for (const auto& z:mods) {
                if (z.m>n) break;
                if (z.near(n) && n%z.m==0) {found=true; break;}
            }
            if (!found) return;
        }
        hits.push_back(start);
    }

    void around(U n) {
        for (unsigned i=0;i<8 && i<n;++i) verify(n-i);
    }

    // Assign seven increasing small primes to distinct positions.
    // Once the CRT is unique, check for enough further small primes
    // before testing every position by direct trial division.
    void prefix(int next, int left, unsigned used, U r, U m) {
        if (r>X) return;
        if (m>X) {
            if (!r) return;
            ++leaves;
            for (int i=next;left>0 && i<small;++i)
                if (mods[i].near(r)) --left;
            if (left==0) verify(r);
            return;
        }
        // 16 * (3*5*7*11*13*17)^4 already exceeds X.
        assert(left>0);
        for (int i=next;i<=small-left;++i) {
            u64 z=mods[i].m;
            u64 inv=inverse(m%z,z);
            U period=m*z;
            assert(period/z==m);
            u64 off=(z-r%z)%z;
            u64 delta=U(off)*inv%z;
            for (unsigned j=0;j<8;++j) {
                if (!(used&(1u<<j)))
                    prefix(i+1,left-1,used|(1u<<j),r+m*delta,period);
                delta=(delta<inv ? delta+z : delta)-inv;
            }
        }
    }

    void small_case() {
        prefix(0,7,0,0,1);
        std::cout<<"small CRT leaves "<<leaves<<" checked "<<checked<<std::endl;
    }

    // Anchor x at the largest medium prime's multiple and x+d at
    // the second largest's. At most one large prime is needed here.
    void medium_case() {
        for (int j=small;j<medium;++j) {
            u64 b=mods[j].m;
            for (int i=j+1;i<medium;++i) {
                u64 a=mods[i].m;
                U period=U(a)*b;
                U step=U(a)*inverse(a,b);
                U r=0;
                for (int gap=1;gap<=7;++gap) {
                    r+=step;
                    if (r>=period) r-=period;
                    for (int sign:{-1,1}) {
                        // x = -d mod b and x = 0 mod a.
                        for (U x=sign<0 ? r : period-r;x<=top;x+=period) {
                            ++pairs;
                            // Five remaining primes must be below b^(1/4).
                            if (many(x,j,5)) { ++nearby; around(x); }
                        }
                    }
                }
            }
        }
        std::cout<<"medium pairs "<<pairs<<" with five nearby "<<nearby<<" checked "<<checked<<std::endl;
    }

    // Two large multiples are adjacent somewhere in the sorted list
    // if both occur in one block. With just one and at most one medium,
    // the remaining six primes must be small.
    void large_case() {
        std::vector<U> xs;
        for (size_t i=medium;i<mods.size();++i) huge+=top/mods[i].m;
        xs.reserve(huge);
        for (size_t i=medium;i<mods.size();++i)
            for (U n=mods[i].m;n<=top;n+=mods[i].m) xs.push_back(n);
        assert(xs.size()==huge);
        std::sort(xs.begin(),xs.end());
        U prev=0;
        for (U n:xs) {
            if (prev && n-prev<=7) {++adjacent; around(n);}
            if (many(n,small,6)) around(n);
            prev=n;
        }
        std::cout<<"large multiples "<<huge<<" adjacent "<<adjacent<<" checked "<<checked<<std::endl;
    }
};

void run(Search& s) {
    s.small_case();
    s.large_case();
    s.medium_case();
    std::sort(s.hits.begin(),s.hits.end());
    s.hits.erase(std::unique(s.hits.begin(),s.hits.end()),s.hits.end());
}

// Cross-check all branches on pairwise coprime test moduli that
// admit many positive examples. The reference marks every multiple.
void test() {
    constexpr unsigned end=1000000;
    const std::vector<unsigned> mods={16,17,19,21,23,25,29,31,37,41,43,47,53,59,61};
    std::vector<bool> marked(end+8);
    for (unsigned m:mods)
        for (unsigned n=m;n<marked.size();n+=m) marked[n]=true;
    std::vector<U> expected;
    for (unsigned i=1;i<=end;++i)
        if (std::all_of(marked.begin()+i,marked.begin()+i+8,[](bool b){return b;}))
            expected.push_back(i);
    assert(!expected.empty());
    for (int s:{0,6,9,15}) for (int t:{0,6,9,15}) {
        if (t<s) continue;
        Search check(end,mods,s,t);
        run(check);
        assert(check.hits==expected);
    }
    std::cout<<"reference blocks "<<expected.size()<<std::endl;
}

int main(int argc, char** argv) {
    if (argc==2 && std::string(argv[1])=="--test") {test(); return 0;}
    if (argc!=1) return 2;
#ifdef DIRECT_REMAINDERS
    Search s(113,20000);
#else
    Search s(83,24000);
#endif
    run(s);
    for (U n:s.hits) std::cout<<"start "<<decimal(n)<<'\n';
    std::cout<<"through "<<decimal(bound)<<" blocks "<<s.hits.size()<<'\n';
}
