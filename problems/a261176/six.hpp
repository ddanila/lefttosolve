#pragma once
#include "nonlocal.hpp"

namespace delacorte {
// Six moved labels have cycle lengths 6, 4+2, 3+3 or 2+2+2.
// The tests below discard only sets of moves with nonnegative cost change.
struct SixBoard : Board {
    using Cells = std::array<int,6>;
    enum Kind { C6, C42, C33, C222 };
    struct Result {
        int best=0;
        Cells from{}, to{};
        long long count=0;
        void consider(int delta, const Cells& src, const Cells& dst) {
            if (delta>=best) return;
            best=delta;
            from=src;
            to=dst;
        }
        std::vector<int> apply(const std::vector<int>& grid) const {
            auto out=grid;
            if (best<0) for (int i=0; i<6; ++i) out[to[i]]=grid[from[i]];
            return out;
        }
    };
    using Results = std::array<Result,4>;
    alignas(64) int arc[capacity][capacity], tri[capacity][capacity];
    void prepare() {
        if (size<6) return;
        auto v=potentials();
        for (int i=0; i<size; ++i) {
            // |v| <= 16 times the bound on an individual move.
            int deg=std::accumulate(weight[i],weight[i]+size,0);
            if (2LL*(side-1)*(side-1)*(104LL*deg+70LL*size)>=INT_MAX)
                throw std::overflow_error("use wider arithmetic");
            for (int j=0; j<size; ++j) {
                arc[i][j]=move[i][j]+v[i]-v[j];
                if (j==i) { tri[i][j]=0; continue; }
                int t=INT_MAX;
                for (int e=0; e<size; ++e)
                    if (e!=i && e!=j) t=std::min(t,cycle3(i,j,e));
                tri[i][j]=t;
            }
        }
    }
    // Complete a fixed set of four arrows with the arrows e->f and f->g.
    // The vacant slot f runs over all labels other than a,b,c,d,e. Check
    // this exclusion in the scalar recovery pass only.
    template<Kind kind>
    void finish(Result& r, int a, int b, int c, int d, int e) const {
        ++r.count;
        int i=b, j=c, k=kind==C33 ? a : d, l=e;
        int g=kind==C33 ? d : a;
        const int* wa=weight[a];
        const int* wb=weight[b];
        const int* wc=weight[c];
        const int* wd=weight[d];
        const int* we=weight[e];
        const int* start=move[e];
        const int* end=incoming[g];
        int ax=x[i]-x[a], ay=y[i]-y[a];
        int bx=x[j]-x[b], by=y[j]-y[b];
        int cx=x[k]-x[c], cy=y[k]-y[c];
        int dx=x[l]-x[d], dy=y[l]-y[d];
        int hx=wa[e]*ax+wb[e]*bx+wc[e]*cx+wd[e]*dx;
        int hy=wa[e]*ay+wb[e]*by+wc[e]*cy+wd[e]*dy;
        int fixed=move[a][i]+move[b][j]+move[c][k]+move[d][l]-2*(
            wa[b]*dot(a,i,b,j)+wa[c]*dot(a,i,c,k)+wa[d]*dot(a,i,d,l)
           +wb[c]*dot(b,j,c,k)+wb[d]*dot(b,j,d,l)+wc[d]*dot(c,k,d,l));
        auto cost=[&](int f) {
            int ux=x[f]-x[e], uy=y[f]-y[e];
            int vx=x[g]-x[f], vy=y[g]-y[f];
            int tx=wa[f]*ax+wb[f]*bx+wc[f]*cx+wd[f]*dx+we[f]*ux;
            int ty=wa[f]*ay+wb[f]*by+wc[f]*cy+wd[f]*dy+we[f]*uy;
            return fixed+start[f]+end[f]-2*(hx*ux+hy*uy+tx*vx+ty*vy);
        };
        int low=r.best;
        #pragma omp simd reduction(min:low)
        for (int f=0; f<size; ++f)
            low=std::min(low,cost(f));
        if (low>=r.best) return;
        for (int f=0; f<size; ++f) {
            if (f==a || f==b || f==c || f==d || f==e) continue;
            r.consider(cost(f),{a,b,c,d,e,f},{i,j,k,l,f,g});
        }
    }
    // Three swaps. For a fixed pair that beats its proportional share,
    // enumerate every possible last swap.
    void third(Result& r,int a,int b,int c,int d) const {
        int cost=two_swaps(a,b,c,d);
        int ax=x[b]-x[a], ay=y[b]-y[a], cx=x[d]-x[c], cy=y[d]-y[c];
        const int* wa=weight[a];
        const int* wb=weight[b];
        const int* wc=weight[c];
        const int* wd=weight[d];
        for (int e=0; e<size-1; ++e) {
            if (e==a || e==b || e==c || e==d) continue;
            ++r.count;
            int p=wa[e]-wb[e], q=wc[e]-wd[e];
            const int* se=swap[e];
            auto total=[&](int f) {
                int ux=x[f]-x[e], uy=y[f]-y[e];
                return cost+se[f]-2*((p-wa[f]+wb[f])*(ax*ux+ay*uy)
                                     +(q-wc[f]+wd[f])*(cx*ux+cy*uy));
            };
            int low=r.best;
            #pragma omp simd reduction(min:low)
            for (int f=e+1; f<size; ++f) low=std::min(low,total(f));
            if (low>=r.best) continue;
            for (int f=e+1; f<size; ++f)
                if (f!=a && f!=b && f!=c && f!=d)
                    r.consider(total(f),{a,b,c,d,e,f},{b,a,d,c,f,e});
        }
    }
    // Four consecutive arrows. Sum the six windows to get 12 times
    // the true change. Only negative windows require the last vertex.
    int window(int a,int b,int c,int d,int e) const {
        return 3*(arc[a][b]+arc[b][c]+arc[c][d]+arc[d][e])
             - 8*(weight[a][b]*dot(a,b,b,c)+weight[b][c]*dot(b,c,c,d)
                 +weight[c][d]*dot(c,d,d,e))
             -12*(weight[a][c]*dot(a,b,c,d)+weight[b][d]*dot(b,c,d,e)
                 +weight[a][d]*dot(a,b,d,e));
    }
    // Minimum change of a four-cycle starting with a->b. It is safe
    // to include labels that will later be used by the disjoint swap.
    struct Quads {
        alignas(64) int value[capacity][capacity], tail[capacity];
    };
    int quad(int a,int b,Quads& cache) const {
        int low=INT_MAX;
        const int ax=x[b]-x[a], ay=y[b]-y[a];
        const int* wa=weight[a];
        const int* wb=weight[b];
        for (int c=0; c<size; ++c) {
            if (c==a || c==b) continue;
            const int* wc=weight[c];
            const int* fc=move[c];
            const int* end=incoming[a];
            int bx=x[c]-x[b], by=y[c]-y[b];
            int prefix=move[a][b]+move[b][c]-2*wa[b]*(ax*bx+ay*by);
            int cx=wa[c]*ax+wb[c]*bx, cy=wa[c]*ay+wb[c]*by;
            int local=INT_MAX;
            #pragma omp simd reduction(min:local)
            for (int d=0; d<size; ++d) {
                int ux=x[d]-x[c], uy=y[d]-y[c];
                int vx=x[a]-x[d], vy=y[a]-y[d];
                int cross=cx*ux+cy*uy+wa[d]*(ax*vx+ay*vy)
                    +wb[d]*(bx*vx+by*vy)+wc[d]*(ux*vx+uy*vy);
                int value=prefix+fc[d]+end[d]-2*cross;
                cache.value[c][d]=value;
                local=std::min(local,index[d]!=a && index[d]!=b && index[d]!=c ? value : INT_MAX);
            }
            cache.tail[c]=local;
            low=std::min(low,local);
        }
        return low;
    }
    // If the 4+2 change is negative, start the cycle just after the
    // last minimum partial sum of the four interaction surpluses. Then
    // the first surplus and the sum of the first two are both positive.
    void with_swap(Result& r,const Quads& cache,int a,int b,int c,int d) const {
        int ux=x[d]-x[c], uy=y[d]-y[c];
        const int* wc=weight[c];
        const int* wd=weight[d];
        int t=swap[c][d], u=(wc[a]-wd[a])*dot(a,b,c,d);
        for (int e=0; e<size; ++e) {
            if (e==a || e==b || e==c || e==d) continue;
            int v=(wc[b]-wd[b])*dot(b,e,c,d);
            if (cache.tail[e]+t>=std::min(8*u,4*(u+v))) continue;
            ++r.count;
            int base=t-2*(u+v), coeff=wc[e]-wd[e];
            const int* q=cache.value[e];
            auto total=[&](int f) {
                int z=coeff*(ux*(x[f]-x[e])+uy*(y[f]-y[e]));
                int last=(wc[f]-wd[f])*(ux*(x[a]-x[f])+uy*(y[a]-y[f]));
                return q[f]+base-2*(z+last);
            };
            int low=r.best;
            #pragma omp simd reduction(min:low)
            for (int f=0; f<size; ++f) low=std::min(low,total(f));
            if (low>=r.best) continue;
            for (int f=0; f<size; ++f) {
                if (f==a || f==b || f==c || f==d || f==e) continue;
                r.consider(total(f),{a,b,c,d,e,f},{b,e,d,c,f,a});
            }
        }
    }

    Results six() {
        Results out;
        if (size<6) return out;
        prepare();
        #pragma omp parallel
        {
            Results local;
            Quads cache;
            #pragma omp for schedule(dynamic,1)
            for (int a=0; a<size; ++a) for (int b=0; b<size; ++b) {
                if (b==a) continue;
                int t=tri[a][b], q=quad(a,b,cache);
                int ax=x[b]-x[a], ay=y[b]-y[a];
                const int* wa=weight[a];
                const int* wb=weight[b];
                for (int c=0; c<size; ++c) {
                    if (c==a || c==b) continue;
                    int bx=x[c]-x[b], by=y[c]-y[b];
                    int pref=3*(arc[a][b]+arc[b][c]);
                    int ab=wa[b]*(ax*bx+ay*by);
                    const int* ac=arc[c];
                    const int* sc=swap[c];
                    const int* tc=tri[c];
                    // Split twice the window into a first path, a last
                    // path and two disjoint arrows. Test all three forms
                    // together with the other three cycle types.
                    auto screen=[&](int d) {
                        int ux=x[d]-x[c], uy=y[d]-y[c];
                        int dotac=ax*ux+ay*uy;
                        int bc=wb[c]*(bx*ux+by*uy);
                        int both=pref+3*ac[d]-24*wa[c]*dotac-8*(ab+bc);
                        int path=both-8*std::max(ab,bc);
                        int ends=3*(arc[a][b]+ac[d])-24*wa[c]*dotac;
                        int trid=t+tc[d]-18*wa[c]*dotac;
                        int quadpair=q+sc[d]-8*(wa[c]-wa[d])*dotac;
                        int pairs=swap[a][b]+sc[d]-4*(wa[c]-wb[c]-wa[d]+wb[d])*dotac;
                        int best=std::min(path,std::min(ends,trid));
                        int mixed=std::min(quadpair,(a<b && a<c) ? pairs : 0);
                        if (index[d]>c) best=std::min(best,mixed);
                        return index[d]!=a && index[d]!=b && index[d]!=c ? best : 0;
                    };
                    int low=0;
                    #pragma omp simd reduction(min:low)
                    for (int d=0; d<size; ++d) low=std::min(low,screen(d));
                    if (low>=0) continue;
                    for (int d=0; d<size; ++d) {
                        if (screen(d)>=0) continue;
                        int ux=x[d]-x[c], uy=y[d]-y[c];
                        int dotac=ax*ux+ay*uy;
                        int bc=wb[c]*(bx*ux+by*uy);
                        int both=pref+3*ac[d]-24*wa[c]*dotac-8*(ab+bc);
                        bool first=both<8*ab, last=both<8*bc;
                        bool ends=3*(arc[a][b]+ac[d])<24*wa[c]*dotac;
                        bool triples=t+tc[d]<18*wa[c]*dotac;
                        bool mixed=d>c && q+sc[d]<8*(wa[c]-wa[d])*dotac;
                        if (a<b && a<c && c<d &&
                            swap[a][b]+sc[d]<4*(wa[c]-wb[c]-wa[d]+wb[d])*dotac)
                            third(local[C222],a,b,c,d);
                        if (mixed) with_swap(local[C42],cache,a,b,c,d);
                        if (!(first || last || ends || triples)) continue;
                        for (int e=0; e<size; ++e) {
                            if (e==a || e==b || e==c || e==d) continue;
                            if (first && window(a,b,c,d,e)<0)
                                finish<C6>(local[C6],a,b,c,d,e);
                            if (last && window(e,a,b,c,d)<0)
                                finish<C6>(local[C6],e,a,b,c,d);
                            if (ends && window(a,b,e,c,d)<0)
                                finish<C6>(local[C6],a,b,e,c,d);
                            if (triples) {
                                // Start the first triangle at an arrow of
                                // maximal interaction with c->d.
                                int u=wa[c]*dotac;
                                int v=wb[c]*dot(b,e,c,d);
                                int z=weight[e][c]*dot(e,a,c,d);
                                if (u>=v && u>=z && cycle3(a,b,e)+tc[d] < 6*(u+v+z))
                                    finish<C33>(local[C33],a,b,e,c,d);
                            }
                        }
                    }
                }
            }
            #pragma omp critical
            for (int k=0; k<4; ++k) {
                out[k].count+=local[k].count;
                out[k].consider(local[k].best,local[k].from,local[k].to);
            }
        }
        return out;
    }
};
}
