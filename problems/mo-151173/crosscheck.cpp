// Independent enumeration through degree 44. Generate the complete first
// row language, then multiply the known prefixes from row 9 down to row 1.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

// Compile with -DPREFIX to allow every sign after the initial run.
#ifdef WIDTH
constexpr int D = 43;
static_assert(WIDTH >= 2);
#elif defined(PREFIX)
constexpr int D = 52;
#else
constexpr int D = 44;
#endif
using Word = uint64_t;
struct Node { int child[2] = {}; };
vector<Node> trie(1);

// Choose any next radix. A radix exceeding the remaining precision
// gives the same truncated prefix as the first one beyond that precision.
void generate(int place, Word prefix) {
    if (place > D) {
        if (prefix & 2) return; // normalize the linear coefficient
        int v = 0;
        for (int i = 1; i <= D; ++i) {
            int b = (prefix >> i) & 1;
            if (!trie[v].child[b]) {
                trie[v].child[b] = trie.size();
                trie.emplace_back();
            }
            v = trie[v].child[b];
        }
        return;
    }
    for (int radix = 2; radix <= D/place+1; ++radix) {
        for (int negative = 0; negative <= 1; ++negative) {
            Word w = prefix;
            for (int i = place; i <= D && i < radix*place; ++i) {
                Word bit = ((prefix >> (i%place)) & 1) ^ ((i/place)%2 & negative);
                w |= bit << i;
            }
            generate(place*radix, w);
        }
    }
}

using Poly = array<int,D+1>;
Poly row[10];
long long countAt[D+1];

int drift(int d) {
    Poly p{1};
    for (int k = 9; k >= 1; --k) {
        Poly q = p;
        for (int i = k; i < d; i += k)
            for (int j = 0; j <= d-i; ++j)
                q[i+j] += row[k][i]*p[j];
        p = q;
    }
    return p[d];
}

void visit(int d, int v) {
    ++countAt[d-1];
    if (d > D) return;
    int b = drift(d);
    int factors[9], size = 0;
    for (int k = 1; k <= 9; ++k)
        if (d%k == 0) factors[size++] = k;
    for (int mask = 0; mask < (1<<size); ++mask) {
#ifdef WIDTH
        int sign = (mask & 1) ? -1 : 1;
        bool next = d != 1 || sign == 1;
        if (d >= WIDTH && d % WIDTH != 0)
            next = sign == row[1][d % WIDTH] * row[1][d - d % WIDTH];
#elif defined(PREFIX)
        int next = d > 27 || !(mask&1);
#else
        int next = trie[v].child[mask&1];
#endif
        if (!next || abs(b+size-2*__builtin_popcount(mask)) > 1) continue;
        for (int i = 0; i < size; ++i)
            row[factors[i]][d] = (mask>>i)&1 ? -1 : 1;
        visit(d+1, next);
    }
}

int main() {
#if !defined(PREFIX) && !defined(WIDTH)
    generate(1,0);
#endif
    visit(1,0);
    long long total = 0;
    for (int i = 0; i <= D; ++i) {
        cout << i << " " << countAt[i] << '\n';
        total += countAt[i];
    }
    cout << "Total " << total << '\n';
    assert(countAt[D-1] && !countAt[D]);
}
