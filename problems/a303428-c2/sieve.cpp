// Independent check via Fermat's sum of two squares theorem.
// g++ -O3 -march=native -std=c++17 -fopenmp sieve.cpp
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>
using U = std::uint64_t;
struct Strike { U jump,init,p; };
int main(int argc,char **argv){
    if(argc!=2) return 2;
    const U top=std::stoull(argv[1]);
    if(top<2 || top > (U(1)<<35)) return 3;
    const U bound=3*top+2;
    std::vector<Strike> strikes;
    std::vector<bool> composite(330000,false);
    for(U p=2;p*p<=bound;++p){
        if(composite[p]) continue;
        for(U j=p*p;j<composite.size();j+=p) composite[j]=true;
        if(p==3 || p%4!=3) continue;
        for(U d=p;d<=bound;){
            // d divides 3j+2 when j = (a*d-2)/3 mod d, a in {1,2}.
            U a=(d%3==1?2:1);
            strikes.push_back({d,(d*a-2)/3,p});
            if(d>bound/(p*p)) break;
            d*=p*p;
        }
    }
    const long words=top/64+1;
    std::vector<U> reject(words);
    U representable=0;
    // Create the rejection mask in disjoint pieces. A value with odd
    // part 1 mod 4 can only fail if a bad prime <= its square root occurs.
    #pragma omp parallel for reduction(+:representable) schedule(dynamic)
    for(long i=0;i<words;i+=8192){
        long end=std::min(words,i+8192);
        U begin=64*i,limit=std::min<U>(top+1,64*end);
        for(U w=begin;w<limit;w+=64){
            U bits=0,m=3*w+2;
            for(unsigned k=0;k<64;++k,m+=3){
                U lsb=m&(-m);
                if((2*lsb)&m) bits|=U(1)<<k;
            }
            reject[w>>6]=bits;
        }
        for(const auto &s:strikes){
            U d=s.jump,p=s.p;
            U j=begin+(s.init+d-begin%d)%d;
            if(j>=limit) continue;
            // Multiples of d except those with an extra factor p.
            U k=((3*j+2)/d)%p,skip=(p-k)*(p%3==1?(2*p+1)/3:(p+1)/3)%p;
            for(;j<limit;j+=d){
                if(skip){ reject[j/64]|=U(1)<<(j%64); --skip; }
                else skip=p-1;
            }
        }
        for(long j=i;j<end;++j){
            U keep=~reject[j];
            if(j==words-1) keep&=~U(0)>>(63-(top%64));
            representable+=__builtin_popcountll(keep);
        }
    }
    const U invalid=~U(0);
    std::vector<U> sums;
    for(U b=1;b<top;b*=3) for(U a=1;a<=b && a+b<=top;a*=3) sums.push_back(a+b);
    assert(std::is_sorted(sums.begin(),sums.end()));
    std::vector<U> hist(sums.size()),maxn(sums.size());
    U failures=0;
    #pragma omp parallel
    {
        std::vector<U> counts(sums.size()),ext(sums.size());
        #pragma omp for reduction(+:failures) schedule(dynamic,16384)
        for(long w=0;w<words;++w){
            U unmet=(w==0?invalid<<2:invalid);
            if(w==words-1) unmet&=invalid>>(63-(top%64));
            for(size_t z=0;z<sums.size() && unmet;++z){
                U shift=sums[z],offset=shift%64;
                long j=w-long(shift/64);
                if(j<0) break;
                U blocked=reject[j]<<offset;
                if(offset) blocked|=(j?reject[j-1]:invalid)>>(64-offset);
                U hit=unmet&~blocked;
                if(hit){
                    counts[z]+=__builtin_popcountll(hit);
                    ext[z]=std::max<U>(ext[z],w*64+63-__builtin_clzll(hit));
                    unmet&=blocked;
                }
            }
            failures+=__builtin_popcountll(unmet);
        }
        #pragma omp critical
        for(size_t z=0;z<hist.size();z++) {
            hist[z]+=counts[z]; maxn[z]=std::max(maxn[z],ext[z]);
        }
    }
    std::cout<<"norms "<<representable<<"\n";
    U total=0;
    for(size_t z=0;z<hist.size();++z) if(hist[z]){
        std::cout<<"rank "<<z+1<<" shift "<<sums[z]<<" count "<<hist[z]<<" max "<<maxn[z]<<"\n";
        total+=hist[z];
    }
    assert(total+failures==top-1);
    std::cout<<"covered "<<total<<" exceptions "<<failures<<"\n";
    return failures?1:0;
}
