// Read the prime-power patterns from signatures.py. All arithmetic is integral.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using U = unsigned __int128;
using List = std::vector<U>;
constexpr U X = U(1562970672840810344ULL)*10000 + 1368;

std::vector<int> primes;
int cut[3], budget;
long long tested, survivors;

// For each missing layer occurrence charge at least the ratio of
// the first unused prime to the missing prime. Round down at each step.
void test(U x) {
    ++tested;
    if (x % 16 == 0 || x % 16 > 8) return;
    int cost = 1;
    for (int p : primes) {
        if (p >= cut[0]) break;
        int d = 1;
        for (int q : cut) {
            if (p >= q) break;
            d *= p;
            int actual = int((x+7)/d - (x-1)/d);
            for (int i = actual; i < 1+7/d; ++i) {
                cost = cost*q/p;
                if (cost > budget) return;
            }
        }
    }
    ++survivors;
}

// A basis element is 1 modulo d and 0 modulo the other powers.
U basis(U m, int d) {
    U u = m/d;
    int r = int(u%d);
    for (int i = 1; i < d; ++i)
        if (std::int64_t(i)*r%d == 1) return u*i;
    std::abort();
}

void extend(List& a, U step, U m, int d) {
    size_t n = a.size();
    // Only distinct residues of the eight offsets are needed.
    for (int i = 1; i < std::min(d,8); ++i)
        for (size_t j = 0; j < n; ++j) {
            U v = a[a.size()-n]+step;
            a.push_back(v >= m ? v-m : v);
        }
}

void solve(const std::vector<int>& powers) {
    U m = 1;
    for (int d : powers) m *= d;
    assert(X < m && m < (U(1)<<126));
    List left{0}, right{0};
    for (int d : powers) {
        if (d == 1) continue;
        U u = basis(m,d);
        if (left.size() <= right.size()) extend(left,m-u,m,d);
        else extend(right,u,m,d);
    }
    std::sort(left.begin(),left.end());
    std::sort(right.begin(),right.end());
    // Each CRT result is l-r mod m. Shift l by m and include both
    // r and r+m, so every positive result <= X occurs exactly once.
    size_t n = right.size();
    for (size_t i = 0; i < n; ++i) right.push_back(right[i]+m);
    size_t j = 0;
    for (U v : left) {
        U l = v+m;
        while (j < right.size() && right[j] < l-X) ++j;
        for (size_t i = j; i < right.size() && right[i] < l; ++i)
            test(l-right[i]);
    }
}

int main() {
    for (int p = 2; p < 400; ++p) {
        bool prime = true;
        for (int q : primes) if (p%q == 0) prime = false;
        if (prime) primes.push_back(p);
    }
    int a,b,c,n,jobs=0;
    while (std::cin >> a >> b >> c >> budget >> cut[0] >> cut[1] >> cut[2] >> n) {
        assert(cut[0] < 400 && budget < 2000);
        std::vector<int> powers(n);
        for (int& d : powers) if (!(std::cin >> d)) return 2;
        solve(powers);
        ++jobs;
    }
    std::cout << jobs << " patterns, " << tested << " starts, "
              << survivors << " survivors\n";
    return !std::cin.eof() || jobs == 0 || survivors != 0;
}
