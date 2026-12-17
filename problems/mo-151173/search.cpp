// Flat prefixes of products of mixed-radix signed geometric series.
// Fresh coefficient recurrence from @manolosake, LTS note #2422296.
// Each constrained row may switch its block ratio at ANY nested scales.
#include <algorithm>
#include <array>
#include <string>
#include <cassert>
#include <cstdlib>
#include <iostream>
using namespace std;

constexpr int H = 128, N = 9;
using Row = array<int,H+1>;
Row signAt[N+1], partial[N+1], offsetAt[N+1], witness[N+1];
int width;
int block[N+1], best, initial, fixedThrough;
// PartitionNine.seed106 in upstream mo-151173.R1, Git blob 9000c33770.
// The masks start at j=1. Substitute -x to normalize the linear sign.
int seed(int k, int j) {
    constexpr unsigned __int128 masks[] = {0,
        (unsigned __int128)46029439630534ULL*1000000000000000000ULL + 487897943779170531ULL,
        6560803062808576ULL,13358858240ULL,19623936,922965,59989,6229,469,1973};
    return (((masks[k] >> (j-1)) & 1) ^ ((k*j)%2)) ? -1 : 1;
}
bool unrestricted[N+1];
long long visited;

void degree(int d);

void choose(int d, int k, int sum) {
    if (k > N) {
        if (abs(sum) > 1) return;
        // The intermediate products can now be committed at degree d.
        int value = 0;
        for (int i = 1; i <= N; ++i) {
            value += offsetAt[i][d];
            if (d%i == 0) value += signAt[i][d/i];
            partial[i][d] = value;
        }
        assert(value == sum);
        if (d > best) {
            best = d;
            copy_n(signAt, N+1, witness);
        }
        if (d < H) degree(d+1);
        return;
    }
    if (d%k) return choose(d,k+1,sum);
    int j = d/k;
    // A freely signed copy of the initial block. The sign of each
    // block is its leading entry because the constant term is +1.
    if (k == 1 && width && j >= width && j%width) {
        signAt[k][j] = signAt[k][j%width] * signAt[k][j-j%width];
        return choose(d,k+1,sum+signAt[k][j]);
    }
    int previous = block[k];
    // Up to j-1 the signs agree with the first block of length L,
    // repeated with multiplier signAt[L]. A change is possible only
    // at a multiple of L. The first discrepancy fixes the new L.
    int expected = j == 1 ? 1 :
        signAt[k][j%previous] * ((j/previous)%2 ? signAt[k][previous] : 1);
    if (d <= fixedThrough) {
        signAt[k][j] = seed(k,j);
        return choose(d,k+1,sum+signAt[k][j]);
    }
    signAt[k][j] = expected;
    choose(d,k+1,sum+expected);
    if (d == 1 || (k == 1 && j <= initial)) return; // x -> -x
    if (unrestricted[k] || j%previous == 0) {
        signAt[k][j] = -expected;
        block[k] = j;
        choose(d,k+1,sum-expected);
        block[k] = previous;
    }
}

void degree(int d) {
    ++visited;
    int sum = 0;
    for (int k = 2; k <= N; ++k) {
        int v = 0;
        for (int j = 1; j*k < d; ++j)
            v += signAt[k][j]*partial[k-1][d-j*k];
        offsetAt[k][d] = v;
        sum += v;
    }
    choose(d,1,sum);
}

int main(int argc, char **argv) {
    for (int k = 1; k <= N; ++k) {
        signAt[k][0] = block[k] = 1;
    }
    for (int i = 1; i < argc; ++i) {
        if (string(argv[i]) == "--width") {
            assert(argc == 3 && i == 1);
            width = atoi(argv[++i]);
            assert(2 <= width && width <= H);
            fill_n(unrestricted+1,N,true);
            continue;
        }
        if (string(argv[i]) == "--seed") {
            assert(i+1 < argc);
            fixedThrough = atoi(argv[++i]);
            assert(0 <= fixedThrough && fixedThrough <= 106);
            fill_n(unrestricted+1,N,true);
            continue;
        }
        if (argv[i][0] == '+') {
            initial = atoi(argv[i]+1);
            continue;
        }
        int k = atoi(argv[i]);
        assert(1 <= k && k <= N);
        unrestricted[k] = true;
    }
    degree(1);
    cout << best << ' ' << visited;
    for (int k = 1; k <= N; ++k) {
        cout << ' ';
        for (int j = 0; j*k <= best; ++j)
            cout << (witness[k][j] == 1 ? '+' : '-');
    }
    cout << endl;
}
