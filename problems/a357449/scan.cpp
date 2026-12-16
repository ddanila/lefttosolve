// A357449. Track binary substrings and used terms in separate bitsets.
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
using Word = std::uint64_t;
constexpr int bits = 25, limit = 1<<bits;
std::vector<Word> seen(limit/64 + 2), used(limit/64 + 2);
void mark(std::vector<Word>& table, int x) {
    table[x/64] |= Word(1) << (x%64);
}
bool has(const std::vector<Word>& table, int x) {
    return table[x/64] >> (x%64) & 1;
}
int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int count = std::stoi(argv[1]);
    if (count < 1 || count >= limit/2) return 2;
    mark(used,0);
    int m=0, gap=1, forced=0, records=0, fixed=0;
    unsigned tail=0;
    for (int i=1; i<=count; ++i) {
        int x=-1;
        for (int j=gap/64; 64*j+m<limit; ++j) {
            int k=j+m/64, r=m%64;
            Word mask=seen[k]>>r;
            if (r) mask |= seen[k+1]<<(64-r);
            Word free=~(used[j]|mask);
            if (free) {
                x=64*j+__builtin_ctzll(free);
                break;
            }
        }
        if (x<1 || x+m>=limit) return 1;
        if (i<=76) std::cout << i << " " << x << "\n";
        if (x==i) ++fixed;
        if (x==gap && x>1 && ((x+m)&(x+m-1))==0) ++forced;
        if (x>m) ++records;
        m=std::max(m,x);
        mark(used,x);
        while (has(used,gap)) ++gap;
        for (int b=31-__builtin_clz(x); b>=0; --b) {
            tail=(tail<<1 | ((x>>b)&1)) & (limit-1);
            // Each set bit begins a positive binary word ending here.
            for (unsigned w=tail; w; w^=1u<<(31-__builtin_clz(w))) mark(seen,w);
        }
        if (i==count || i==100000 || i==1000000)
            std::cerr << "terms " << i << " max " << m << " gap " << gap
                      << " forced " << forced << " records " << records
                      << " fixed " << fixed << "\n";
    }
}
