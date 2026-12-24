// Independent full-period path sieve. For primes 5..499, x^3+ux+v.
// All field coordinates are reduced between products. Use int64 for
// polynomial arithmetic and exponents, including p^3.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using I = std::int64_t;
struct E {
    I a,b,c;
    bool operator==(E y) const {return a==y.a && b==y.b && c==y.c;}
    bool operator<(E y) const {return a!=y.a?a<y.a:b!=y.b?b<y.b:c<y.c;}
};
constexpr E zero{0,0,0}, one{1,0,0};
struct Field {
    I p,u,v,root,degree;
    I sq[500],inv[500];
    I mod(I x) const {x%=p;return x<0?x+p:x;}
    E elt(I a,I b,I c) const {
        if (degree==2) {a-=c*(root*root+u); b-=root*c; c=0;}
        return {mod(a),mod(b),mod(c)};
    }
    E times(E x,E y) const {
        I h=x.b*y.c+x.c*y.b;
        return elt(x.a*y.a-v*h,x.b*y.a+x.a*y.b-u*h-v*x.c*y.c,
                   x.a*y.c+x.b*y.b+x.c*y.a-u*x.c*y.c);
    }
    E add(E x,I a,E y,I b) const {return elt(a*x.a+b*y.a,a*x.b+b*y.b,a*x.c+b*y.c);}
    E pow(E x,I k) const {
        E z=one;
        while(k){if(k&1)z=times(z,x);x=times(x,x);k/=2;}
        return z;
    }
    bool sqrt(E x,E &w) const {
        if(x==zero){w=zero;return true;}
        if(degree==3){
            E n=pow(x,p*p+p+1);
            assert(!n.b && !n.c);
            I s=sq[n.a];
            if(s<0)return false;
            w=times({s,0,0},pow(x,p*p*p-1-(p*p+p)/2));
        } else {
            // beta = alpha + root/2 has beta^2 = D, a nonsquare.
            I half=(p+1)/2,t=mod(root*half),D=mod(t*t-root*root-u);
            I a=mod(x.a-x.b*t),b=x.b;
            I r=sq[mod(a*a-D*b*b)];
            if(r<0)return false;
            I m=sq[mod((a+r)*half)];
            if(m<=0)m=sq[mod((a-r)*half)];
            if(m>0){
                I l=mod(b*inv[mod(2*m)]);
                w=elt(m+t*l,l,0);
            } else {
                if(b || sq[mod(a*inv[D])]<0)return false;
                I l=sq[mod(a*inv[D])];
                w=elt(t*l,l,0);
            }
        }
        assert(times(w,w)==x);
        return true;
    }
    E shift(I j) const {return elt(j*j*j+u*j,3*j*j,3*j);}
    bool path() const {
        std::set<E> states{add(zero,0,shift(1),-1)};
        for(I j=1;j<p;++j){
            E a=shift(1-j),b=shift(-j);
            std::set<E> next;
            for(E z:states){
                E h=add(times(a,a),1,times(b,z),4),w;
                if(sqrt(h,w))for(I s:{1,-1}){
                    E t=add(w,s*(p+1)/2,a,-(p+1)/2);
                    if(t==zero)return true;
                    next.insert(t);
                }
            }
            if(next.empty())return false;
            states.swap(next);
        }
        return true;
    }
    bool units(const std::vector<I> &a,I start) const {
        // At a zero middle height, an admissible transition restores
        // every unit. Start immediately after that transition.
        std::set<I> states;
        for(I i=1;i<p;++i)states.insert(i);
        for(I j=start;j<start+p;++j){
            I x=a[j%p],y=a[(j+1)%p],z=a[(j+2)%p];
            std::set<I> next;
            for(I b:states){
                I n=mod(x*b*b+z-b*y);
                if(!y){if(!n){for(I i=1;i<p;++i)next.insert(i);break;}}
                else if(n) next.insert(mod(n*inv[y]));
            }
            if(next.empty())return false;
            states.swap(next);
        }
        return true;
    }
    void run(I prime) {
        p=prime;
        std::fill_n(sq,p,-1);
        for(I i=0;i<p;++i){
            sq[mod(i*i)]=i;
            for(I j=1;j<p;++j)if(mod(i*j)==1)inv[i]=j;
        }
        for(u=0;u<p;++u)for(v=0;v<p;++v){
            if(!mod((u+1)*(u+1)*(4*u+1)+27*v*v))continue;
            std::vector<I> a(p);
            int count=0;
            for(I j=0;j<p;++j){
                a[j]=mod(j*j*j+u*j+v);
                if(!a[j]){root=j;++count;}
            }
            if(count && !units(a,root))continue;
            if(count<2){
                degree=count?2:3;
                // A repeated rational root can also be the only root.
                if((!count || mod(4*u*u*u+27*v*v)) && !path())continue;
            }
            std::cout<<p<<" "<<u<<" "<<v<<"\n";
        }
        std::cout.flush();
    }
};
int main(int argc,char**argv){
    Field f{};
    for(int i=1;i<argc;++i){
        int p=std::atoi(argv[i]);
        if(p<5||p>499)return 2;
        for(int j=2;j*j<=p;++j)if(p%j==0)return 2;
        f.run(p);
    }
}
