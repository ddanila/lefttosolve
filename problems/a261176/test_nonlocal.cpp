#include "six.hpp"
#include <cassert>
#include <random>

// Match the statement literally, using ordered pairs even on the diagonal.
static long long direct(int n, const std::vector<int>& grid) {
    long long value = 0;
    for (int i=0; i<n*n; ++i) for (int j=0; j<n*n; ++j) {
        int dx=i/n-j/n, dy=i%n-j%n;
        value += 1LL*std::gcd(grid[i],grid[j])*(dx*dx+dy*dy);
    }
    assert(value%2==0);
    return value/2;
}

// Every derangement on a five-set is a five-cycle or a triple and a pair.
static int five_direct(int n, const std::vector<int>& grid) {
    long long base=direct(n,grid), best=0;
    for (int a=0; a<n*n; ++a)
    for (int b=a+1; b<n*n; ++b)
    for (int c=b+1; c<n*n; ++c)
    for (int d=c+1; d<n*n; ++d)
    for (int e=d+1; e<n*n; ++e) {
        std::array<int,5> cells{a,b,c,d,e}, p=cells;
        while (std::next_permutation(p.begin(),p.end())) {
            int k=0;
            while (k<5 && p[k]!=cells[k]) ++k;
            if (k!=5) continue;
            auto after=grid;
            for (int t=0; t<5; ++t) after[cells[t]]=grid[p[t]];
            best=std::min(best,direct(n,after)-base);
        }
    }
    return int(best);
}

// Group derangements by cycle lengths without using any pruning rule.
static std::array<int,4> six_direct(int n, const std::vector<int>& grid) {
    long long base=direct(n,grid);
    std::array<int,4> best{};
    std::vector<bool> selected(n*n);
    if (n*n<6) return best;
    std::fill_n(selected.begin(),6,true);
    do {
        std::array<int,6> cells{}, p{0,1,2,3,4,5};
        int j=0;
        for (int i=0; i<n*n; ++i) if (selected[i]) cells[j++]=i;
        while (std::next_permutation(p.begin(),p.end())) {
            int k=0;
            while (k<6 && p[k]!=k) ++k;
            if (k!=6) continue;
            auto after=grid;
            int two=0;
            bool triples=true;
            for (int t=0; t<6; ++t) {
                after[cells[t]]=grid[cells[p[t]]];
                two+=p[p[t]]==t;
                triples&=p[p[p[t]]]==t;
            }
            int kind=two==6 ? 3 : two>0 ? 1 : triples ? 2 : 0;
            best[kind]=std::min(best[kind],int(direct(n,after)-base));
        }
    } while (std::prev_permutation(selected.begin(),selected.end()));
    return best;
}

int main() {
    static delacorte::SixBoard board;
    std::array<int,4> seen{};
    std::mt19937 rand(11821219);
    int trials=0, improved=0, cycles=0, mixed=0;
    for (int n=2; n<=4; ++n) {
        std::vector<int> grid(n*n);
        std::iota(grid.begin(),grid.end(),1);
        for (int round=0; round<(n==2?24:n==3?48:6); ++round) {
            if (n>2) std::shuffle(grid.begin(),grid.end(),rand);
            const long long base=direct(n,grid);
            board.load(n,grid);
            assert(base==board.score(grid));
            std::array<int,4> best{INT_MAX,INT_MAX,INT_MAX,INT_MAX};
            // Every move of support 2..4 occurs in a permutation of some
            // four-set. Classify by support and whether the square is identity.
            for (int a=0; a<n*n; ++a)
            for (int b=a+1; b<n*n; ++b)
            for (int c=b+1; c<n*n; ++c)
            for (int d=c+1; d<n*n; ++d) {
                std::array<int,4> to{a,b,c,d};
                std::array<int,4> p{0,1,2,3};
                while (std::next_permutation(p.begin(),p.end())) {
                    auto after=grid;
                    int moved=0;
                    bool paired=true;
                    for (int i=0; i<4; ++i) {
                        moved += i!=p[i];
                        paired &= p[p[i]]==i;
                        after[to[p[i]]]=grid[to[i]];
                    }
                    int kind=(moved==4 && paired ? 3 : moved-2);
                    best[kind]=std::min(best[kind],int(direct(n,after)-base));
                }
            }
            assert(board.minima()==best);
            for (int v : best) assert(direct(n,board.witness(v))==base+v);
            auto five=board.five();
            assert(five.best==five_direct(n,grid));
            assert(direct(n,five.apply(grid))==base+five.best);
            if (five.best<0) ++(five.mixed ? mixed : cycles);
            improved += *std::min_element(best.begin(),best.end())<0;
            if (n<4 || !round) {
                auto six=board.six();
                auto ref=six_direct(n,grid);
                for (int i=0; i<4; ++i) {
                    assert(six[i].best==ref[i]);
                    assert(direct(n,six[i].apply(grid))==base+ref[i]);
                    seen[i]+=ref[i]<0;
                }
            }
            ++trials;
            if (n==2) std::next_permutation(grid.begin(),grid.end());
        }
    }
    for (int cnt : seen) assert(cnt>0);
    assert(improved>0 && improved<trials && mixed>0 && cycles>0);
    try {
        board.load(2,{1,2,3,3});
        return 1;
    } catch (const std::invalid_argument&) {}
    std::cout << trials << " boards matched direct enumeration, "
              << improved << " admit improvements\n";
}
