// Stream certificates. A prime with unit denominators and no root suffices
// by the decomposition group argument in Words.md, even at ramified primes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using Word = std::array<int,12>;
struct Field {
    int p;
    std::vector<int> inv, root;
    explicit Field(int q):p(q),inv(q),root(q,-1) {
        inv[1]=1;
        for(int i=2;i<p;i++) inv[i]=p-int(int64_t(p/i)*inv[p%i]%p);
        for(int i=0;i<=p/2;i++) root[int64_t(i)*i%p]=i;
    }
    bool rejects(const Word& w,int start,int n) const {
        int a[2048], b[2048], *src=a,*dst=b;
        int t=0,m=1;
        if(w[n-1]%p==0) return false;
        src[0]=p-w[n-1]%p;
        for(int i=n-2;i>=start;--i) {
            int u=(t+p-w[i]%p)%p;
            if(!u) return false;
            int k=0;
            for(int j=0;j<m;j++) {
                int r=root[(t*t+4*u*src[j])%p];
                if(r<0) continue;
                dst[k++]=((p-t+r)*inv[2])%p;
                if(r) dst[k++]=((2*p-t-r)*inv[2])%p;
            }
            std::swap(src,dst);
            m=k; t=u;
        }
        return !m;
    }
    bool forward(const Word& w,int start,int n) const {
        int height=-std::accumulate(w.begin()+start,w.begin()+n-1,0);
        int mul[12],next[12];
        for(int i=start;i<n-1;i++){
            int u=(height%p+p)%p;
            if(!u) return false;
            mul[i]=inv[u];
            height+=w[i];
            next[i]=(height%p+p)%p;
        }
        for(int x=0;x<p;x++) {
            int v=x;
            for(int i=start;i<n-1;i++) v=int(int64_t(v)*(v+next[i])*mul[i]%p);
            if((v+w[n-1])%p==0) return false;
        }
        return true;
    }
};
int main(int argc,char** argv){
    int size=argc>1?std::stoi(argv[1]):100;
    int limit=argc>2?std::stoi(argv[2]):500;
    if(size<2||size>500||limit<5||limit>5000) return 2;
    std::vector<Field> fields;
    for(int p=5;p<=limit;p+=2){
        int i=3;
        for(;i*i<=p&&p%i;i+=2){}
        if(i*i>p) fields.emplace_back(p);
    }
    std::vector<Word> paths;
    for(int a=1;a<=size;a++) for(int b=1;b<=size;b++) paths.push_back({a*a,b*b});
    for(int n=3;n<=12;n++){
        std::vector<Word> kept;
        uint64_t checked=0;
        int changes=0, maxp=0;
        for(auto w:paths) for(int e=1;e<=size;e++){
            w[n-1]=e*e;
            bool reject=false;
            if(w[n-2]!=e*e) for(int start=n-3;start>=0&&!reject;start--){
                int common=0;
                for(int i=start;i<n;i++) common=std::gcd(common,w[i]);
                Word v{};
                for(int i=start;i<n;i++) v[i]=w[i]/common;
                for(const auto& f:fields) if(f.rejects(v,start,n)){
                    if(!f.forward(v,start,n)) throw std::logic_error("disagreement");
                    maxp=std::max(maxp,f.p);
                    if(size<=10) {
                        std::cerr<<n<<" "<<start<<" "<<f.p;
                        for(int i=0;i<n;i++) std::cerr<<" "<<w[i];
                        std::cerr<<"\n";
                    }
                    checked++; reject=true; break;
                }
            }
            if(!reject) {
                if(size>10 && w[n-2]!=e*e) {
                    for(int i=0;i<n;i++) std::cerr<<w[i]<<(i+1==n?"\n":" ");
                }
                if(w[n-2]!=e*e) changes++;
                kept.push_back(w);
            }
        }
        std::cout<<size<<" "<<n<<" "<<kept.size()<<" "<<checked<<" "<<changes<<" "<<maxp<<std::endl;
        if(!changes) return 0;
        if(n==12) for(auto w:kept) if(w[n-2]!=w[n-1]){
            for(int d:w) std::cout<<d<<" ";
            std::cout<<"\n";
        }
        paths.swap(kept);
    }
    return 1;
}
