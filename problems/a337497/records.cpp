// Emit each strict record of cnt(k), including k=1.
#include <cstdint>
#include <cstdio>
#include <vector>

using I = std::int64_t;
constexpr I limit = 100000000;

// Large bases can qualify only at the units digit. Pair divisors of k+1
// to count those, then check higher digits only in the remaining bases.
static int exact(I k) {
    int count = 1; // base k+1
    for (I b = 2; b*(b-1) <= k; ++b) {
        if ((k+1)%b == 0) {
            if (b*b <= k+1) count += (b*b == k+1 ? 1 : 2);
            continue;
        }
        for (I x = k/b; x; x /= b) {
            if (x%b == b-1) {
                ++count;
                break;
            }
        }
    }
    return count;
}

int main() {
    // At most 10000 bases and 26 higher positions per base. For any
    // fixed position the intervals do not overlap. Omit ends beyond limit.
    std::vector<int> bound(limit+1);
    for (I b = 2; b*(b-1) <= limit; ++b) {
        for (I w = b; w*(b-1) <= limit; w *= b) {
            for (I k = w*(b-1); k <= limit; k += b*w) {
                ++bound[k];
                if (k+w <= limit) --bound[k+w];
            }
        }
    }
    int active = 0;
    for (I k = 1; k <= limit; ++k) {
        active += bound[k];
        bound[k] = active;
    }
    // Count each pair of nontrivial divisors once and include k+1 below.
    for (I b = 2; b*b <= limit+1; ++b) {
        ++bound[b*b-1];
        for (I k = b*b+b-1; k <= limit; k += b) bound[k] += 2;
    }
    int record = 0;
    for (I k = 1; k <= limit; ++k) {
        if (bound[k]+1 <= record) continue;
        int n = exact(k);
        if (n > bound[k]+1) return 1;
        if (n > record) {
            std::printf("%lld %d\n", static_cast<long long>(k), n);
            record = n;
        }
    }
    return 0;
}
