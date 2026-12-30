// Sweep a303428-c2. Build with g++ -O3 -march=native -fopenmp -std=c++17
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>
using U = std::uint64_t;
using Vec = std::vector<U>;
static auto epoch=std::chrono::steady_clock::now();
static double elapsed(){
    return std::chrono::duration<double>(std::chrono::steady_clock::now()-epoch).count();
}
int main(int argc, char **argv){
    if(argc!=2) return 2;
    const U N=std::stoull(argv[1]);
    if(N<2 || N>(U(1)<<35)) return 3;
    Vec a,shifts;
    for(std::int64_t x=0;;++x){
        U low=x*(3*x-2),high=x*(3*x+2);
        if(low>N) break;
        a.push_back(low);
        if(x && high<=N) a.push_back(high);
    }
    assert(std::is_sorted(a.begin(),a.end()));
    for(U p=1;p<N;p*=3)
        for(U q=p;p+q<=N;q*=3) shifts.push_back(p+q);
    std::sort(shifts.begin(),shifts.end());
    assert(std::adjacent_find(shifts.begin(),shifts.end())==shifts.end());
    const std::int64_t len=N/64+1;
    Vec pairs(len,0);
    U count=0,support=0;
    std::cerr<<"n=2.."<<N<<", "<<a.size()<<" octagonal values, "<<shifts.size()<<" distinct shifts\n";
    // Each block owns disjoint words. For a fixed left summand, the
    // possible right indices are a contiguous range in the sorted list.
    constexpr int stripe=1<<14;
    #pragma omp parallel for reduction(+:count,support) schedule(dynamic)
    for(std::int64_t i=0;i<len;i+=stripe){
        U lo=i*64,hi=std::min<U>((i+stripe)*64,N+1);
        auto end=a.end(),start=a.end();
        for(auto j=a.begin();j<a.end() && 2*(*j)<hi;++j){
            while(end>j && end[-1]+*j>=hi) --end;
            if(start>end) start=end;
            while(start>j && start[-1]+*j>=lo) --start;
            if(start<j) start=j;
            count+=end-start;
            for(auto k=start;k<end;++k){
                U s=*j+*k;
                pairs[s>>6]|=U(1)<<(s&63);
            }
        }
        for(std::int64_t k=i;k<std::min(len,i+stripe);++k)
            support+=__builtin_popcountll(pairs[k]);
    }
    std::cerr<<"pair sums done in "<<elapsed()<<" s\n";
    std::cout<<"pairs "<<count<<" distinct "<<support<<"\n";
    // For every word retain the bits without a witness yet. Only
    // the first two bits (n=0,1) and bits above the requested N are ignored.
    Vec first(shifts.size()+1),last(shifts.size()+1);
    U failures=0,uncovered=0,largest=0;
    #pragma omp parallel
    {
        Vec hist(shifts.size()+1),maxn(shifts.size()+1);
        #pragma omp for schedule(dynamic,32768)
        for(std::int64_t i=0;i<len;++i){
            U missing=~U(0);
            if(!i) missing&=~U(3);
            if(i==len-1) missing&=~U(0)>>(63-(N&63));
            size_t k=0;
            while(missing && k<shifts.size()){
                U s=shifts[k++];
                auto j=i-std::int64_t(s>>6);
                if(j<0) break;
                unsigned r=s&63;
                U found=pairs[j]<<r;
                if(j && r) found|=pairs[j-1]>>(64-r);
                if((found&missing)!=0){
                    hist[k]+=__builtin_popcountll(found&missing);
                    maxn[k]=std::max<U>(maxn[k],64*i+63-__builtin_clzll(found&missing));
                    missing&=~found;
                }
            }
            if(missing){
                #pragma omp critical
                {
                    failures+=__builtin_popcountll(missing);
                    while(missing){
                        U n=64*i+__builtin_ctzll(missing);
                        if(!uncovered || n<uncovered) uncovered=n;
                        largest=std::max(largest,n);
                        missing&=missing-1;
                    }
                }
            }
        }
        #pragma omp critical
        for(size_t k=1;k<hist.size();k++){
            first[k]+=hist[k];
            last[k]=std::max(last[k],maxn[k]);
        }
    }
    U total=0;
    for(size_t k=1;k<first.size();k++) if(first[k]){
        std::cout<<"rank "<<k<<" shift "<<shifts[k-1]<<" count "<<first[k]<<" max "<<last[k]<<"\n";
        total+=first[k];
    }
    assert(total+failures==N-1);
    std::cout<<"covered "<<total<<" exceptions "<<failures<<" first "<<uncovered<<" last "<<largest<<"\n";
    std::cerr<<"finished in "<<elapsed()<<" s\n";
    return failures?1:0;
}
