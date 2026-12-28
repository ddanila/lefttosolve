// Independent finite check for oeis-a056828.R1.H1.R1.H2.
// Credit to @Cameron-Lyons for the reduction, local rotations and exclusion rules.
// See README.md for the argument and the sources. The input is a list of tests.
// Only other positions are transported on each move.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;
using Z = int64_t;
using V = array<Z,3>;
using M = array<V,3>;
using B = mpz_class;
using Big = array<array<B,3>,3>;
using Word = uint64_t;
constexpr int MAX_N = 8;
constexpr Z L = 14875492302093720LL;
constexpr M id = {{{1,0,0},{0,1,0},{0,0,1}}};
const vector<int> aux = {11,23,31,41,43,47};

void ensure(bool ok, const string &what) {
    if (!ok) throw runtime_error(what);
}
Z mod(Z x, Z p) { return (x % p + p) % p; }
Z dot(V x, V y) { return inner_product(x.begin(),x.end(),y.begin(),Z(0)); }
V scale(V x, Z n) { for (auto &a : x) a *= n; return x; }
V residue(V x, Z p) { for (auto &a : x) a = mod(a,p); return x; }
V transform3(M a, V x) { return {dot(a[0],x),dot(a[1],x),dot(a[2],x)}; }
M transpose(M a) {
    for(int i=0;i<3;i++) for(int j=0;j<i;j++) swap(a[i][j],a[j][i]);
    return a;
}
M times(M a, M b) {
    M t=transpose(b);
    for(auto &c:t) c=transform3(a,c);
    return transpose(t);
}
V cross(V x,V y) {
    return {x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]};
}
V ray(V x, int p) {
    x=residue(x,p);
    for(auto a:x) if(a){
        for(int i=1;i<p;i++) if(i*a%p==1) return residue(scale(x,i),p);
        throw runtime_error("invalid modulus");
    }
    return {};
}
vector<V> rays(int p){
    vector<V> ans={{0,0,1}};
    for(int a=0;a<p;a++){
        ans.push_back({0,1,a});
        for(int b=0;b<p;b++) ans.push_back({1,a,b});
    }
    return ans;
}
bool square(Z n,int p){
    for(int i=1;i<p;i++) if(mod(n-i*i,p)==0) return true;
    return false;
}

struct Form {
    int d, prime, factor;
    V par;
    explicit Form(int t): d(t),prime(t==2?3:5),factor(t==2?3:1),
      par(t==2 ? V{1,0,0}:V{1,1,1}) {
        ensure(t==2 || t==5,"unexpected form");
        for(int x=0;x<8;x++) for(int y=0;y<8;y++) for(int z=0;z<8;z++){
            V v={x,y,z};
            if(q(v)*factor%8!=7) continue;
            if(t==2 && y%2==1) swap(v[0],v[1]);
            ensure(residue(v,2)==par,"parity orientation");
        }
    }
    V dual(V v) const {v[2]*=d;return v;}
    Z q(V v) const {return dot(v,dual(v));}
    bool forbidden(V v) const {return v[d==2?0:2]%prime==0;}
    bool similarity(M a, int p) const {
        auto b=transpose(a);
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)
            if(dot(b[i],dual(b[j]))!=p*p*dot(id[i],dual(id[j])))return false;
        return residue(transform3(a,par),2)==par;
    }
    vector<M> autos() const {
        vector<M> a;
        for(int swapxy=0;swapxy<=int(d==5);swapxy++) for(int s=0;s<4;s++){
            M g=id;
            if(swapxy)swap(g[0],g[1]);
            for(int i=0;i<2;i++) if((s>>i)&1)g[i]=scale(g[i],-1);
            ensure(similarity(g,1),"symmetry");
            a.push_back(g);
        }
        return a;
    }
    // Generate numerator matrices independently from their columns.
    vector<M> moves(int p) const {
        vector<V> unit;
        for(int i=-p;i<=p;i++)for(int j=-p;j<=p;j++){
            Z r=p*p-i*i-j*j;
            for(int k=0;k*k*d<=r;k++)if(k*k*d==r){
                unit.push_back({i,j,k});
                if(k)unit.push_back({i,j,-k});
            }
        }
        vector<M> a;
        for(V x:unit)for(V y:unit)if(dot(dual(x),y)==0){
            V t=cross(x,y);
            t[0]*=d;t[1]*=d;
            if(residue(t,p)!=V{})continue;
            for(auto &u:t)u/=p;
            M g=transpose({x,y,t});
            if(d==2 && (g[0][0]%2)==0)swap(g[0],g[1]);
            if(similarity(g,p))a.push_back(g);
        }
        return a;
    }
};

// Verify exactly the basis-vector identity and the trace and norm bounds from H2.
// A cross product of rows of A - sign(A) p^k I finds a candidate primitive axis.
Z certify(const Form &f,int p,const vector<M> &steps) {
    if(steps.empty() || steps.size()>96)return 0;
    Big a{};
    for(int i=0;i<3;i++)a[i][i]=1;
    B n=1;
    int sign=1;
    for(const M &g:steps){
        ensure(f.similarity(g,p),"invalid cycle move");
        Z det=dot(g[0],cross(g[1],g[2]));
        ensure(abs(det)==p*p*p,"determinant");
        if(det<0) sign=-sign;
        Big t{};
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)
            t[i][j]+=g[i][k]*a[k][j];
        a=t;n*=p;
    }
    B tr=a[0][0]+a[1][1]+a[2][2]-sign*n;
    if(n<=1 || gcd(tr,n)!=1)return 0;
    Big h=a;
    for(int i=0;i<3;i++)h[i][i]-=sign*n;
    for(int i=0;i<3;i++){
        array<B,3> w;
        for(int j=0;j<3;j++){
            int u=(j+1)%3,v=(j+2)%3,k=(i+1)%3;
            w[j]=h[i][u]*h[k][v]-h[i][v]*h[k][u];
        }
        B div=gcd(w[0],gcd(w[1],w[2]));
        if(div==0)continue;
        for(auto &x:w)x/=div;
        B norm=f.factor*(w[0]*w[0]+w[1]*w[1]+f.d*w[2]*w[2]);
        if(norm<=0 || norm>1000000)return 0;
        for(int j=0;j<3;j++){
            array<B,3> v;
            for(int r=0;r<3;r++){
                v[r]=(r==j ? B(n*n) : B(0))-tr*a[r][j];
                for(int s=0;s<3;s++)v[r]+=a[r][s]*a[s][j];
            }
            for(int r=0;r<3;r++)for(int s=0;s<3;s++)
                ensure(v[r]*w[s]==v[s]*w[r],"basis identity");
        }
        return norm.get_si();
    }
    return 0;
}

struct Slot {
    int p, need;
    vector<V> tokens;
    vector<vector<int>> edges;
    // Plane tokens are isotropic rays. Verify the count on every possible source ray.
    Slot(const Form &f,int k,int mode,bool label):p(abs(k)),need(k>0?2:1){
        ensure(p>2 && p<=61 && L%p==0,"allowed prime");
        for(int j=2;j<p;j++)ensure(p%j,"composite input");
        auto projective=rays(p);
        for(V x:projective){
            if(label){
                if(!f.forbidden(x) && square(f.q(x)*mode,p))tokens.push_back(x);
            } else if(f.q(x)%p==0)tokens.push_back(x);
        }
        ensure(tokens.size()>0 && tokens.size()<=62,"token range");
        edges.resize(tokens.size());
        for(V x:projective){
            if(label){
                if(f.q(x)%p!=0 && square(f.q(x)*mode,p) && !f.forbidden(x))
                    ensure(find(tokens.begin(),tokens.end(),x)!=tokens.end(),"color coverage");
            }else{
                int count=0;
                for(auto y:tokens) if(!mod(dot(x,f.dual(y)),p))count++;
                ensure(count==(!mod(f.q(x),p)?1:square(-f.d*f.q(x),p)?2:0),"direction count");
            }
        }
    }
};
constexpr Word idx(int i,int u){return Word(u+1)<<(6*i);}
constexpr int at(Word w,int i){return int((w>>(6*i))&63)-1;}
constexpr Word clearAt(Word w,int i){return w&~(Word(63)<<(6*i));}
constexpr Word invalid=~Word(0);
struct Action {
    M a;
    int forget;
    array<array<Word,63>,MAX_N> map{};
    Word push(Word v) const {
        Word w=0;
        for(int j=0;v;j++,v>>=6)w|=map[j][v&63];
        return w;
    }
};
struct Rules {
    Form f;
    vector<Slot> slots;
    vector<Action> move,group;
    int n;
    Action action(const M &a,int i){
        Action g{a,i};
        for(int j=0;j<n;j++)if(i!=j){
            auto &s=slots[j];
            for(int u=0;u<int(s.tokens.size());u++){
                V x=ray(transform3(a,s.tokens[u]),s.p);
                if(j==0 && f.forbidden(x)){
                    g.map[j][u+1]=invalid;
                }else{
                    auto it=find(s.tokens.begin(),s.tokens.end(),x);
                    ensure(it!=s.tokens.end(),"transport image");
                    g.map[j][u+1]=idx(j,int(it-s.tokens.begin()));
                }
            }
        }
        return g;
    }
    Rules(int mode,const vector<int> &pr):f(mode/10),n(1+int(pr.size())){
        ensure(n<=MAX_N,"too many slots");
        slots.emplace_back(f,-f.prime,mode%10,true);
        for(int p:pr)slots.emplace_back(f,p,mode%10,false);
        for(M g:f.autos())group.push_back(action(g,-1));
        for(int i=0;i<n;i++){
            Slot &s=slots[i];
            auto gen=f.moves(s.p);
            set<V> used;
            for(M g:gen){
                V normal{};
                for(auto r:g)if(ray(r,s.p)!=V{})normal=ray(r,s.p);
                if(normal==V{} || !used.insert(normal).second)continue;
                for(auto r:g)ensure(ray(r,s.p)==V{} || ray(r,s.p)==normal,"row span");
                int which=int(move.size());
                move.push_back(action(g,i));
                for(int u=0;u<int(s.tokens.size());u++){
                    V x=s.tokens[u];
                    if(i==0 ? residue(transform3(g,x),s.p)==V{} : ray(f.dual(x),s.p)==normal)
                        s.edges[u].push_back(which);
                }
            }
            if(i)for(auto &v:s.edges)ensure(!v.empty(),"missing rotation");
        }
    }

};

// Each slot has a low digit and an optional high digit, in increasing
// order. Projection sets the slot to zero. A missing digit means that no
// condition is imposed on the absent token, even in a cycle.
struct State {
    Word lo=0, hi=0;
    bool operator==(const State&) const=default;
    auto operator<=>(const State&) const=default;
    State project(int j) const {return {clearAt(lo,j),clearAt(hi,j)};}
    bool bad() const {return lo==invalid;}
    State add(int j,int a,int b=-1) const {
        return {lo|idx(j,a),hi|idx(j,b)};
    }
    Word mask(int j) const {
        int a=at(lo,j),b=at(hi,j);
        Word x=a<0?0:Word(1)<<a;
        return b<0?x:x|(Word(1)<<b);
    }
};
struct Hash {
    size_t operator()(const State &w) const {
        Word x=w.lo ^ (w.hi*0x9e3779b97f4a7c15ULL);
        return (x^(x>>28))*0x7f4a7c15ULL;
    }
};
State push(const Action &g,State s) {
    State t{g.push(s.lo),g.push(s.hi)};
    if(t.bad())return t;
    for(Word v=t.hi;v;){
        int j=countr_zero(v)/6;
        int a=at(t.lo,j),b=at(t.hi,j);
        if(b<a)t=t.project(j).add(j,b,a);
        v=clearAt(v,j);
    }
    return t;
}

template<class T> using Dict=unordered_map<State,T,Hash>;

struct Check {
    Rules r;
    vector<State> words;
    Z loops=0,large=0,longest=0,entered=0,largest=0;
    int wave=0;
    explicit Check(int code,const vector<int>& tests):r(code,tests){}
    State canon(State s) const {
        State best=s;
        for(auto &g:r.group)best=min(best,push(g,s));
        return best;
    }
    // With no exit, if these incidence requirements occur then we can
    // use any one of them, in any order, once per position. A move which
    // forces a forbidden color suffices to discard the whole requirement.
    // Here we use increasing order only. All other orders remain available
    // in the actual deletion passes.
    bool possible(State w,int from,int end) const {
        if(w.bad())return false;
        if(!end || at(w.lo,0)<0)return true;
        for(int i=from;i<end;i++){
            for(Word x=w.mask(i);x;x&=x-1)
                for(int k:r.slots[i].edges[countr_zero(x)])
                    if(!possible(push(r.move[k],w),i+1,end))return false;
        }
        return true;
    }
    // For each raw key with position i omitted, intersect over all
    // possible tokens at i. If the intersection contains a token, that
    // token must occur at every genuine arrival. An absent key has no
    // possible arrival at all.
    struct Bucket { Word forced=~Word(0); int example=-1; };

    bool pass(int i,vector<bool>& gone,bool seek){
        Dict<Bucket> db;
        for(int k=0;k<int(words.size());k++){
            for(auto &g:r.group){
                State w=push(g,words[k]);
                auto &e=db[w.project(i)];
                e.forced&=w.mask(i);e.example=k;
            }
        }
        bool change=false;
        for(int k=0;k<int(words.size());k++)if(!gone[k]){
            const State &w=words[k];
            for(Word x=w.mask(i);x;x&=x-1){
                for(int e:r.slots[i].edges[countr_zero(x)]){
                    State y=push(r.move[e],w);
                    if(y.bad() || !db.count(y)){
                        gone[k]=true;
                        change=true;
                    }
                }
            }
        }
        if(!seek || change)return change;
        // A node is a partial assignment with exactly one chosen token
        // at the move prime, plus a matrix. Record only moves where this
        // chosen token is forced by the complete data at the other primes.
        struct Node {State source; int edge,example;};
        vector<Node> nodes;
        Dict<vector<int>> edges;
        for(auto &[key,b]:db)for(Word x=b.forced;x;x&=x-1){
            auto u=countr_zero(x);
            State src=key.add(i,u);
            for(int e:r.slots[i].edges[u]){
                edges[src].push_back(int(nodes.size()));
                nodes.push_back({src,e,b.example});
            }
        }
        const int p=r.slots[i].p;
        vector<int> next(nodes.size(),-1);
        for(int k=0;k<int(nodes.size());k++){
            const auto &v=nodes[k];
            const auto &g=r.move[v.edge];
            State y=push(g,v.source);
            auto it=db.find(y);
            if(it==db.end())continue;
            for(Word x=it->second.forced;x;x&=x-1){
                for(int idx2:edges.at(y.add(i,countr_zero(x)))){
                    M b=times(r.move[nodes[idx2].edge].a,g.a);
                    if(any_of(b.begin(),b.end(),[&](V z){return residue(z,p)!=V{};})){
                        next[k]=idx2;break;
                    }
                }
                if(next[k]!=-1)break;
            }
        }
        vector<int> mark(nodes.size(),-1);
        for(int k=0;k<int(nodes.size());k++){
            int t=k;
            while(t!=-1 && mark[t]==-1){mark[t]=k;t=next[t];}
            if(t<0 || mark[t]!=k)continue;
            vector<M> mats;
            vector<int> remove;
            int a=t;
            do{
                auto &v=nodes[a];
                mats.push_back(r.move[v.edge].a);
                remove.push_back(v.example);
                a=next[a];
            }while(a!=t);
            Z q=certify(r.f,p,mats);
            if(!q)continue;
            for(int j:remove)gone[j]=true;
            large=max(large,q);longest=max(longest,Z(mats.size()));loops++;
            change=true;
        }
        return change;
    }
    bool run() {
        words.push_back({});
        for(int j=0;j<r.n;j++){
            auto &s=r.slots[j];
            vector<State> out;
            for(State w:words){
                Word bits=0;
                for(int u=0;u<int(s.tokens.size());u++)
                    if(possible(w.add(j,u),1,j+1))bits|=Word(1)<<u;
                while(bits){
                    int u=countr_zero(bits);
                    bits&=bits-1;
                    if(s.need==1){
                        State v=w.add(j,u);
                        out.push_back(canon(v));
                    }else for(Word z=bits;z;z&=z-1){
                        State v=w.add(j,u,countr_zero(z));
                        out.push_back(canon(v));
                    }
                }
            }
            sort(out.begin(),out.end());
            out.erase(unique(out.begin(),out.end()),out.end());
            words.swap(out);
            largest=max(largest,Z(words.size()));entered+=Z(words.size());
            bool seek=false;
            while(!words.empty()){
                wave++;
                vector<bool> gone(words.size(),false);
                bool change=false;
                for(int i=j;i>=0;i--)
                    change|=pass(i,gone,seek && !change);
                if(change){
                    int t=0;
                    for(int i=0;i<int(words.size());i++)if(!gone[i])words[t++]=words[i];
                    words.resize(t);
                    seek=false;
                }else if(seek)break;
                else seek=true;
            }
            if(words.empty())return true;
        }
        return false;
    }
};
using Test=pair<int,vector<int>>;

// Derive the local supply directly for q=m and q=m/3. At p in aux
// the three possibilities are the two disjoint split cases and m=0.
int supply(int d,int n,int p){
    if(n%p==0)return 1;
    return square(-d*n,p)?2:0;
}
int cover(const vector<Test> &tests){
    for(int p:aux){
        set<pair<int,int>> pairs;
        for(int n=0;n<p;n++)pairs.emplace(supply(5,3*n,p),supply(2,n,p));
        ensure(pairs==set<pair<int,int>>{{1,1},{0,2},{2,0}},"prime alternatives");
    }
    set<pair<int,int>> modes;
    for(int n=0;n<15;n++)if(n%3 && n%5){
        int x=square(3*n,5)?51:52;
        int y=n%3==1?21:22;
        ensure(supply(5,3*n,3)==1 && supply(2,n,5)==(x==51?2:0),"small primes");
        modes.emplace(x,y);
    }
    ensure(modes.size()==4,"small residue modes");
    int count=0,num=1;
    for(size_t j=0;j<aux.size();j++)num*=3;
    for(auto [x,y]:modes)for(int w=0;w<num;w++){
        int v=w;
        array<int,62> a{},b{};
        a[3]=1;b[5]=(x==51?2:0);
        for(int p:aux){
            a[p]=v%3;
            b[p]=2-a[p];
            v/=3;
        }
        bool ok=false;
        for(auto &[code,t]:tests){
            if(code!=x && code!=y)continue;
            const auto &s=(code==x ? a : b);
            if(all_of(t.begin(),t.end(),[&](int p){return s[abs(p)]>=(p>0?2:1);})){
                ok=true;break;
            }
        }
        ensure(ok,"uncovered assignment: "+to_string(x)+" "+to_string(y)+" "+to_string(w));
        ++count;
    }
    return count;
}

int main(int argc,char **argv){
    try{
        ensure(argc==2,"pass trials.txt");
        ifstream input(argv[1]);
        ensure(bool(input),"cannot open file");
        vector<pair<int,vector<int>>> trials;
        string line;
        while(getline(input,line)){
            istringstream row(line);
            int mode,p;
            ensure(bool(row>>mode),"missing mode");
            ensure(mode==21 || mode==22 || mode==51 || mode==52,"mode");
            vector<int> t;
            while(row>>p){
                ensure(p>=-61 && p<=61 && p!=0,"prime range");
                ensure(t.empty() || abs(t.back())<abs(p),"order");
                ensure((p==-3 && mode/10==5) || (p==5 && mode/10==2) ||
                    find(aux.begin(),aux.end(),abs(p))!=aux.end(),"prime not allowed");
                t.push_back(p);
            }
            ensure(!t.empty() && row.eof(),"invalid row");
            trials.emplace_back(mode,t);
        }
        int count=cover(trials);
        Z nw=0,nl=0,sz=0,ma=0;
        int n=0,failed=0;
        for(const auto &[code,t]:trials){
            Check c(code,t);
            bool ok=c.run();
            cout<<++n<<" "<<(ok?"OK":"MISS")<<" "<<c.entered<<" "<<c.loops
                <<" "<<c.longest<<" "<<c.large<<" "<<code;
            for(int p:t)cout<<" "<<p;
            cout<<endl;
            if(!ok){failed++;continue;}
            nw+=c.entered;nl+=c.loops;sz=max(sz,c.longest);ma=max(ma,c.large);
        }
        ensure(failed==0,"unresolved trials: "+to_string(failed));
        cout<<"all "<<count<<" assignments covered by "<<n<<" trials"<<endl;
        cout<<"words "<<nw<<" loops "<<nl<<" length "<<sz<<" norm "<<ma<<endl;
    } catch(const exception &e){cerr<<e.what()<<endl;return 1;}
}
