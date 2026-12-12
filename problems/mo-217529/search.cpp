// Look for distinct shortest words with identical generator indices in
// the orbit of two vectors under the unreduced Burau representation.
// A hit needs a separate proof of equality in the Artin group.
#include <array>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int P=65521, t=7;
constexpr int inverse() {
    for(int i=1;i<P;i++) if(t*i%P==1) return i;
    return 0;
}
constexpr long long u=inverse();
#ifndef STRANDS
#define STRANDS 4
#endif
constexpr int N=STRANDS, letters=2*(N-1);
using Point=array<unsigned short,2*N>;
Point step(Point v,int j) {
    for(int i=j/2;i<2*N-1;i+=N) {
        int x=v[i],y=v[i+1];
        if(j%2==0) {
            v[i]=(x+P+t*(y+P-x))%P;
            v[i+1]=x;
        } else {
            v[i]=y;
            v[i+1]=(y+u*(x+P-y))%P;
        }
    }
    return v;
}
struct Hash {
    size_t operator()(const Point& v) const {
        size_t h=0;
        for(auto x:v) h=(h^x)*1099511628211ULL;
        return h;
    }
};
struct Info {int depth; unsigned last;};
unordered_map<Point,Info,Hash> seen;
char letter(int j) {return (j%2?'A':'a')+j/2;}
bool intersect(const Point& a,const Point& b,int n,string x,string y) {
    if(!n) {
        cout<<x<<" =? "<<y<<endl;
        return true;
    }
    unsigned m=seen.at(a).last,k=seen.at(b).last;
    for(int i=0;i<letters;i++) if(m>>i&1)
        for(int j=i&~1;j<(i&~1)+2;j++) if(k>>j&1)
            if(intersect(step(a,i^1),step(b,j^1),n-1,letter(i)+x,letter(j)+y)) return true;
    return false;
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    Point start{};
    unsigned seed=314159;
    for(auto& x:start) {seed=1664525*seed+1013904223; x=seed%P;}
    // Check inverse, commuting and braid relations on a basis.
    for(int k=0;k<2*N;k++) {
        Point v{};
        v[k]=1;
        for(int i=0;i<letters;i++) {
            if(step(step(v,i),i^1)!=v) return 3;
            for(int j=i+2;j<letters;j+=2) {
                auto a=step(step(v,i),j), b=step(step(v,j),i);
                if(j==i+2 ? step(a,i)!=step(b,j) : a!=b) return 4;
            }
        }
    }
    vector<Point> level{start};
    seen[start]={0,0};
    for(int n=1;n<=atoi(argv[1]);n++) {
        vector<Point> next;
        for(const auto& v:level) for(int j=0;j<letters;j++) {
            Point w=step(v,j);
            auto [it,added]=seen.emplace(w,Info{n,0});
            if(added) next.push_back(w);
            if(it->second.depth==n) it->second.last|=1u<<j;
        }
        size_t forks=0;
        for(const auto& w:next) {
            unsigned m=seen.at(w).last;
            for(int j=0;j<letters;j+=2) if((m>>j&3)==3) {
                forks++;
                if(intersect(step(w,j+1),step(w,j),n-1,string(1,letter(j)),string(1,letter(j+1)))) return 0;
            }
        }
        cout<<n<<" states "<<next.size()<<" forks "<<forks<<endl;
        level.swap(next);
    }
}
