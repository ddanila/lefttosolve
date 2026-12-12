// Enumerate the side-six placements close enough to the price bound.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using Mask = uint64_t;
struct Point {
    int x, y;
    int square() const { return x*x+y*y; }
    Point operator+(Point b) const { return {x+b.x,y+b.y}; }
};
Point cell(int i) { return {2*(i/6)-5,2*(i%6)-5}; }
int price(int i) {
    auto [x,y] = cell(i);
    static const int p[3][3]={{0,288,1440},{288,816,2192},{1440,2192,4048}};
    return p[abs(x)/2][abs(y)/2];
}
int phi(int d) {
    int r=0;
    for(int i=1;i<=d;i++) r+=gcd(i,d)==1;
    return r;
}
int net[37][36];
constexpr int record=21350, slack=32;
using Seats = array<unsigned char,37>;
struct Option {
    Mask used=0;
    int cost=0;
    Seats pos{};
};
vector<Option> options[37];
Mask bit(int i) { return Mask(1)<<i; }
int best[37];
int score(const vector<int>& labels,const vector<int>& factors,const Seats& p) {
    int v=0;
    for(int i: labels) v+=net[i][p[i]];
    for(int d:factors) {
        Point sum{};
        for(int i=d;i<=36;i+=d) sum=sum+cell(p[i]);
        v-=phi(d)*sum.square();
    }
    return v;
}
template<class F> void enumerate(const vector<int>& labels, F visit) {
    Seats p{};
    auto go=[&](auto&& self,size_t j,Mask used)->void {
        if(j==labels.size()) { visit(p,used); return; }
        for(int i=0;i<36;i++) {
            if(used&bit(i)) continue;
            p[labels[j]]=i;
            self(self,j+1,used|bit(i));
        }
    };
    go(go,0,0);
}
void simple(vector<int> labels,vector<int> factors) {
    int a=labels.front();
    best[a]=-1000000;
    enumerate(labels,[&](const Seats& p,Mask){
        best[a]=max(best[a],score(labels,factors,p));
    });
    enumerate(labels,[&](const Seats& p,Mask m){
        int loss=best[a]-score(labels,factors,p);
        if(loss<=slack) options[a].push_back({m,loss,p});
    });
}
void large() {
    // The two outer stars meet the middle triple at 24 and 36.
    int mx[10][36]{};
    vector<Option> outer[10][36];
    for(int a:{8,9}) {
        vector<int> labels={a,a*2,a*3,a*4}, factors={a,a*2};
        int end=a==8?24:36;
        fill_n(mx[a],36,-1000000);
        enumerate(labels,[&](const Seats& p,Mask) {
            int& v=mx[a][p[end]];
            v=max(v,score(labels,factors,p));
        });
        enumerate(labels,[&](const Seats& p,Mask m) {
            int loss=mx[a][p[end]]-score(labels,factors,p);
            if(loss<=slack) outer[a][p[end]].push_back({m,loss,p});
        });
    }
    auto middle=[&](const Seats& p) {
        auto s=cell(p[12])+cell(p[24])+cell(p[36]);
        return net[12][p[12]]-phi(12)*s.square()+mx[8][p[24]]+mx[9][p[36]];
    };
    best[8]=-1000000;
    enumerate({12,24,36},[&](const Seats& p,Mask){ best[8]=max(best[8],middle(p)); });
    enumerate({12,24,36},[&](const Seats& p,Mask){
        int loss=best[8]-middle(p);
        if(loss>slack) return;
        for(auto& u:outer[8][p[24]]) for(auto& v:outer[9][p[36]]) {
            int cost=loss+u.cost+v.cost;
            if(cost>slack || (u.used&v.used) || ((u.used|v.used)&bit(p[12]))) continue;
            Option o{u.used|v.used|bit(p[12]),cost,u.pos};
            for(int i:{9,18,27,36}) o.pos[i]=v.pos[i];
            o.pos[12]=p[12];
            options[8].push_back(o);
        }
    });
}
// Choose a representative under coordinate sign changes and exchange.
constexpr int order[]={8,10,6,14,4,11,21,3,7,35,5,25,13,17,2};
constexpr int finish[]={0,0,6,0,4,0,0,3,0,7,0,5,0,0,2};
uint64_t nodes[16]{}, ties=0;
Seats seats;
vector<int> assigned[37];
void join(int depth, Mask used, int budget) {
    nodes[depth]++;
    if(depth==15) {
        for(int i=0;i<36;i++) if(!(used&bit(i))) budget-=best[1]-net[1][i];
        if(budget>=0) {
            int free_labels[]={1,19,23,29,31}, k=0;
            for(int i=0;i<36;i++) if(!(used&bit(i))) seats[free_labels[k++]]=i;
            assert(k==5);
            int direct=0, grid[36]{};
            for(int i=1;i<=36;i++) {
                int x=seats[i];
                assert(!grid[x]);
                grid[x]=i;
                for(int j=1;j<i;j++) {
                    int y=seats[j], dx=x/6-y/6, dy=x%6-y%6;
                    direct+=gcd(i,j)*(dx*dx+dy*dy);
                }
            }
            if(direct!=record || budget!=0) {
                cerr<<"unexpected board "<<direct<<" remaining "<<budget<<endl;
                exit(1);
            }
            if(!ties++) {
                for(int i=0;i<36;i++) cout<<grid[i]<<((i%6==5)?'\n':' ');
            }
        }
        return;
    }
    int a=order[depth];
    for(const auto& opt:options[a]) {
        if((used&opt.used) || opt.cost>budget) continue;
        if(!depth) {
            auto [x,y]=cell(opt.pos[24]);
            if(x<0 || y<x) continue;
        }
        for(int j:assigned[a]) seats[j]=opt.pos[j];
        int left=budget-opt.cost;
        if(int d=finish[depth]) {
            Point sum{};
            for(int j=d;j<=36;j+=d) sum=sum+cell(seats[j]);
            left-=phi(d)*(sum.square()-2*((36/d)%2));
        }
        if(left>=0) join(depth+1,used|opt.used,left);
    }
}
int main() {
    int upper=0;
    for(int i=0;i<36;i++) upper+=price(i);
    for(int d=1;d<=7;d++) upper-=2*phi(d)*((36/d)%2);
    for(int i=1;i<=36;i++) {
        int w=0;
        for(int d=1;d<=18;d++) if(i%d==0) w+=phi(d)*(36/d);
        for(int j=0;j<36;j++) net[i][j]=w*cell(j).square()-price(j);
    }
    for(int a:{1,2,3,4,5,6,7,19,21,23,25,29,31,35}) simple({a},{});
    simple({10,20,30,15},{10,15});
    simple({11,22,33},{11});
    for(int a:{13,14,17}) simple({a,2*a},{a});
    large();
    for(int i=1;i<=36;i++) if(best[i]) {
        cout<<i<<" "<<best[i]<<" "<<options[i].size()<<endl;
        upper+=best[i];
    }
    cout<<"upper "<<upper<<endl;
    if(upper!=4*record+slack) return 2;
    for(int i:order) assigned[i]={i};
    assigned[8]={8,16,24,32,9,18,27,36,12};
    assigned[10]={10,20,30,15};
    assigned[11]={11,22,33};
    for(int i:{13,14,17}) assigned[i]={i,2*i};
    // Check that every table fills exactly its declared labels, and that
    // we charge each remaining centroid after its last label arrives.
    Mask labels=0;
    int charged=0;
    for(size_t depth=0;depth<size(order);depth++) {
        int a=order[depth];
        if(options[a].empty()) return 4;
        for(int i:assigned[a]) {
            if(labels & bit(i)) return 5;
            labels |= bit(i);
        }
        for(const auto& opt:options[a]) {
            Mask occupied=0;
            for(int i:assigned[a]) {
                if(occupied & bit(opt.pos[i])) return 6;
                occupied |= bit(opt.pos[i]);
            }
            if(occupied!=opt.used) return 7;
        }
        if(int d=finish[depth]) {
            for(int j=d;j<=36;j+=d) if(!(labels & bit(j))) return 8;
            charged |= 1<<d;
        }
    }
    for(int i:{1,19,23,29,31}) {
        if(labels & bit(i)) return 9;
        labels |= bit(i);
    }
    if(labels!=bit(37)-2 || charged!=0xfc) return 10;
    join(0,0,slack);
    for(auto count:nodes) cout<<count<<" ";
    cout<<endl<<"record representatives: "<<ties<<endl;
    if(ties!=16) return 3;
    cout<<"maximum "<<record<<endl;
}
