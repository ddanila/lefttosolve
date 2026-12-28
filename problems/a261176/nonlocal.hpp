#pragma once
#include <algorithm>
#include <array>
#include <climits>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace delacorte {
constexpr int limit = 23;
constexpr int capacity = (limit * limit + 15) / 16 * 16;
struct Board {
    int side, size;
    std::vector<int> label;
    alignas(64) int x[capacity], y[capacity], index[capacity];
    alignas(64) int weight[capacity][capacity], move[capacity][capacity];
    alignas(64) int incoming[capacity][capacity], swap[capacity][capacity];

    int dot(int a, int b, int c, int d) const {
        return (x[b]-x[a])*(x[d]-x[c]) + (y[b]-y[a])*(y[d]-y[c]);
    }
    void load(int n, const std::vector<int>& grid) {
        if (n < 2 || n > limit || int(grid.size()) != n*n)
            throw std::invalid_argument("invalid side or cell count");
        side = n;
        size = n*n;
        label = grid;
        auto sorted = label;
        std::sort(sorted.begin(), sorted.end());
        for (int i=0; i<size; ++i) {
            if (sorted[i] != i+1) throw std::invalid_argument("invalid labels");
            x[i] = i % n;
            y[i] = i / n;
            index[i] = i;
        }
        // The gcd-independent part of the score is constant on permutations.
        int max_degree = 0;
        for (int i=0; i<size; ++i) {
            int degree=0, gx=0, gy=0;
            for (int k=0; k<size; ++k) {
                int w = weight[i][k] = (k==i ? 0 : std::gcd(label[i],label[k])-1);
                degree += w;
                gx += w*(x[i]-x[k]);
                gy += w*(y[i]-y[k]);
            }
            max_degree = std::max(max_degree, degree);
            for (int j=0; j<size; ++j) {
                // Cost of moving i alone, even though its new cell is occupied.
                incoming[j][i] = move[i][j] = degree*dot(i,j,i,j)
                    + 2*(gx*(x[j]-x[i]) + gy*(y[j]-y[i]));
            }
        }
        // Each movement and each cross term is bounded by the squared
        // diameter times the corresponding incident weight or twice that.
        if (2LL*(n-1)*(n-1)*(26LL*max_degree + 32LL*size) >= INT_MAX)
            throw std::overflow_error("use wider arithmetic");
        for (int i=0; i<size; ++i)
            for (int j=0; j<size; ++j)
                swap[i][j] = move[i][j]+move[j][i]+2*weight[i][j]*dot(i,j,i,j);
    }
    long long score(const std::vector<int>& grid) const {
        long long value = 0;
        for (int i=0; i<size; ++i)
            for (int j=0; j<i; ++j)
                value += 1LL*std::gcd(grid[i],grid[j])*dot(i,j,i,j);
        return value;
    }
    // A permutation is a sum of one-cell changes and one cross term
    // -2 w_ij <delta_i,delta_j> for each unordered pair of changed labels.
    int cycle3(int a, int b, int c) const {
        return move[a][b]+move[b][c]+move[c][a]
            - 2*(weight[a][b]*dot(a,b,b,c)+weight[a][c]*dot(a,b,c,a)
                 +weight[b][c]*dot(b,c,c,a));
    }
    int cycle4(int a, int b, int c, int d) const {
        return move[a][b]+move[b][c]+move[c][d]+move[d][a]
            - 2*(weight[a][b]*dot(a,b,b,c)+weight[a][c]*dot(a,b,c,d)
                 +weight[a][d]*dot(a,b,d,a)+weight[b][c]*dot(b,c,c,d)
                 +weight[b][d]*dot(b,c,d,a)+weight[c][d]*dot(c,d,d,a));
    }
    int two_swaps(int a, int b, int c, int d) const {
        int coupling = weight[a][c]-weight[b][c]-weight[a][d]+weight[b][d];
        return swap[a][b]+swap[c][d]-2*coupling*dot(a,b,c,d);
    }
    std::array<int,4> minima() const {
        int m2=INT_MAX, m3=INT_MAX, m4=INT_MAX, m22=INT_MAX;
        // Start each cycle at the smallest moved index. For two swaps,
        // pair a with b and require c < d for the other pair.
        #pragma omp parallel for schedule(dynamic,1) reduction(min:m2,m3,m4,m22)
        for (int a=0; a<size-1; ++a) {
            const int* wa = weight[a];
            const int* to_a = incoming[a];
            for (int b=a+1; b<size; ++b) {
                const int* wb = weight[b];
                const int ax=x[b]-x[a], ay=y[b]-y[a];
                const int ab=swap[a][b];
                m2=std::min(m2,ab);
                for (int c=a+1; c<size; ++c) {
                    if (c==b) continue;
                    m3=std::min(m3,cycle3(a,b,c));
                    const int* wc = weight[c];
                    const int* from_c = move[c];
                    const int* cd = swap[c];
                    const int bx=x[c]-x[b], by=y[c]-y[b];
                    const int prefix=move[a][b]+move[b][c]-2*wa[b]*(ax*bx+ay*by);
                    const int cx=wa[c]*ax+wb[c]*bx, cy=wa[c]*ay+wb[c]*by;
                    const int diff=wa[c]-wb[c];
                    int p=INT_MAX, q=INT_MAX;
                    #pragma omp simd reduction(min:p,q)
                    for (int d=a+1; d<size; ++d) {
                        int ux=x[d]-x[c], uy=y[d]-y[c];
                        int vx=x[a]-x[d], vy=y[a]-y[d];
                        int cross=cx*ux+cy*uy+wa[d]*(ax*vx+ay*vy)
                            +wb[d]*(bx*vx+by*vy)+wc[d]*(ux*vx+uy*vy);
                        int v=prefix+from_c[d]+to_a[d]-2*cross;
                        int t=ab+cd[d]-2*(diff-wa[d]+wb[d])*(ax*ux+ay*uy);
                        p=std::min(p,index[d]!=b && index[d]!=c ? v : INT_MAX);
                        q=std::min(q,index[d]!=b && index[d]>c ? t : INT_MAX);
                    }
                    m4=std::min(m4,p);
                    m22=std::min(m22,q);
                }
            }
        }
        return {m2,m3,m4,m22};
    }
    // Vertex potentials telescope around cycles. Short walks give useful
    // potentials without requiring positivity or an optimal assignment.
    std::array<int,capacity> potentials() const {
        std::array<int,capacity> v{};
        for (int step=0; step<16; ++step) {
            auto next=v;
            for (int i=0; i<size; ++i)
                for (int j=0; j<size; ++j)
                    next[j]=std::min(next[j],v[i]+move[i][j]);
            v=next;
        }
        return v;
    }

    struct Five {
        // Only strict improvements matter. Nonnegative changes are clipped to zero.
        int best=0;
        long long five_paths=0, mixed_paths=0;
        bool mixed=false;
        std::array<int,5> cells{};
        std::vector<int> apply(const std::vector<int>& grid) const {
            auto out=grid;
            if (best>=0) return out;
            auto [a,b,c,d,e]=cells;
            out[b]=grid[a];
            if (mixed) {
                out[e]=grid[b]; out[a]=grid[e];
                std::swap(out[c],out[d]);
            } else {
                out[c]=grid[b]; out[d]=grid[c]; out[e]=grid[d]; out[a]=grid[e];
            }
            return out;
        }
    };
    Five five() const {
        const auto v=potentials();
        Five answer;
        #pragma omp parallel
        {
            Five local;
            #pragma omp for schedule(dynamic,1)
            for (int a=0; a<size; ++a) for (int b=0; b<size; ++b) {
                if (b==a) continue;
                int tri=INT_MAX;
                for (int j=0; j<size; ++j) if (j!=a && j!=b)
                    tri=std::min(tri,cycle3(a,b,j));
                const int ax=x[b]-x[a], ay=y[b]-y[a];
                const int* wa=weight[a];
                for (int c=0; c<size; ++c) {
                    if (c==a || c==b) continue;
                    int bx=x[c]-x[b], by=y[c]-y[b];
                    int base=move[a][b]+move[b][c]+v[a]-3*wa[b]*(ax*bx+ay*by);
                    int tx=6*wa[c]*ax+3*weight[b][c]*bx;
                    int ty=6*wa[c]*ay+3*weight[b][c]*by;
                    const int* fc=move[c];
                    const int* sc=swap[c];
                    // Sum the three-edge expressions over all five starts
                    // to get three times the complete change. An improving
                    // cycle must therefore have a negative three-edge path.
                    // For a triple plus a swap the three tests sum to at
                    // most three times the change (tri <= each actual triple).
                    int low=0;
                    #pragma omp simd reduction(min:low)
                    for (int d=0; d<size; ++d) {
                        int ux=x[d]-x[c], uy=y[d]-y[c];
                        int path=base+fc[d]-v[d]-tx*ux-ty*uy;
                        int pair=tri+sc[d]-6*(wa[c]-wa[d])*(ax*ux+ay*uy);
                        int both=std::min(path,index[d]>c ? pair : 0);
                        int value=index[d]!=a && index[d]!=b && index[d]!=c ? both : 0;
                        low=std::min(low,value);
                    }
                    if (low>=0) continue;
                    for (int d=0; d<size; ++d) {
                        if (d==a || d==b || d==c) continue;
                        const int ux=x[d]-x[c], uy=y[d]-y[c];
                        if (base+fc[d]-v[d]-tx*ux-ty*uy < 0) {
                            ++local.five_paths;
                            const int abc=move[a][b]+move[b][c]+fc[d] -
                                2*(wa[b]*dot(a,b,b,c)+wa[c]*dot(a,b,c,d)
                                  +weight[b][c]*dot(b,c,c,d));
                            for (int e=0; e<size; ++e) {
                                if (e==a || e==b || e==c || e==d) continue;
                                int val=abc+move[d][e]+move[e][a]-2*(
                                    wa[d]*dot(a,b,d,e)+weight[b][d]*dot(b,c,d,e)
                                    +weight[c][d]*dot(c,d,d,e)+wa[e]*dot(a,b,e,a)
                                    +weight[b][e]*dot(b,c,e,a)+weight[c][e]*dot(c,d,e,a)
                                    +weight[d][e]*dot(d,e,e,a));
                                if (val<local.best) {
                                    local.best=val; local.mixed=false;
                                    local.cells={a,b,c,d,e};
                                }
                            }
                        }
                        if (d>c && tri+sc[d]-6*(wa[c]-wa[d])*(ax*ux+ay*uy)<0) {
                            ++local.mixed_paths;
                            int initial=sc[d]-2*(wa[c]-wa[d])*dot(a,b,c,d);
                            for (int e=0; e<size; ++e) {
                                if (e==a || e==b || e==c || e==d) continue;
                                int val=initial+cycle3(a,b,e)-2*(
                                    (weight[b][c]-weight[b][d])*dot(b,e,c,d)
                                    +(weight[e][c]-weight[e][d])*dot(e,a,c,d));
                                if (val<local.best) {
                                    local.best=val; local.mixed=true;
                                    local.cells={a,b,c,d,e};
                                }
                            }
                        }
                    }
                }
            }
            #pragma omp critical
            {
                if (local.best<answer.best) {
                    answer.best=local.best;
                    answer.mixed=local.mixed;
                    answer.cells=local.cells;
                }
                answer.five_paths+=local.five_paths;
                answer.mixed_paths+=local.mixed_paths;
            }
        }
        return answer;
    }
    // Only needed on a strict improvement, so a scalar recovery pass suffices.
    std::vector<int> witness(int delta) const {
        std::vector<int> out=label;
        for (int a=0; a<size; ++a) for (int b=a+1; b<size; ++b) {
            if (swap[a][b]==delta) {
                std::swap(out[a],out[b]);
                return out;
            }
            for (int c=a+1; c<size; ++c) if (b!=c) {
                if (cycle3(a,b,c)==delta) {
                    out[b]=label[a]; out[c]=label[b]; out[a]=label[c];
                    return out;
                }
                for (int d=a+1; d<size; ++d) if (d!=b && d!=c) {
                    if (cycle4(a,b,c,d)==delta) {
                        out[b]=label[a]; out[c]=label[b]; out[d]=label[c]; out[a]=label[d];
                        return out;
                    }
                    if (c<d && two_swaps(a,b,c,d)==delta) {
                        std::swap(out[a],out[b]); std::swap(out[c],out[d]);
                        return out;
                    }
                }
            }
        }
        throw std::logic_error("no witness");
    }
};
}
