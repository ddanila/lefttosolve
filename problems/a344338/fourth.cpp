// Exhaustive fourth-power check. Equal sums must have equal 64-bit keys
// in the same band. A repeated key stops the run, even on a false alarm.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <omp.h>

using U = unsigned __int128;
using K = std::uint64_t;
constexpr int bands = 8192;
constexpr U limit = U(10000000000000ULL) * 100000000000000ULL;

// Boundaries need only be monotone, with endpoints zero and limit.
U boundary(int j) {
    // Piecewise integer approximation to limit*(j/bands)^2.5.
    int a = 0;
    while ((a+1)*(a+1) <= j*bands) ++a;
    return (limit * j * j / bands / bands) * a / bands;
}
K key(U x) {
    K z = K(x) ^ (K(x >> 64)*0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return (z ^ (z >> 31)) | 1;
}

// First start index (minus one) whose length-l sum exceeds x.
int past(const std::vector<U>& p, int l, U x) {
    int a = 0, b = int(p.size()) - l;
    while (a < b) {
        const int m = (a + b)/2;
        if (p[m+l] - p[m] <= x) a = m+1;
        else b = m;
    }
    return a;
}

struct Table {
    std::array<std::vector<K>, 1024> groups;
    std::vector<K> slots;
    K run(const std::vector<U>& p, int j) {
        for (auto& g : groups) g.clear();
        U low = boundary(j), high = boundary(j+1);
        if (low >= high) std::abort();
        for (int l = 2; l < int(p.size()) && p[l] <= high; ++l) {
            const int a = past(p,l,low), b = past(p,l,high);
            for (int i = a; i < b; ++i) {
                K k = key(p[i+l]-p[i]);
                groups[k >> 54].push_back(k);
            }
        }
        K count = 0;
        for (auto& g : groups) {
            count += g.size();
            std::size_t size = 1;
            while (size < g.size()*2) size *= 2;
            slots.assign(size, 0);
            for (K k : g) {
                std::size_t i = (k >> 1) & (size-1);
                while (slots[i]) {
                    if (slots[i] == k) {
                        std::cerr << "repeated key in band " << j << " key " << k << '\n';
                        std::abort();
                    }
                    i = (i+1) & (size-1);
                }
                slots[i] = k;
            }
        }
        return count;
    }
};

int main() {
    if (boundary(0) || boundary(bands) != limit) return 1;
    std::vector<U> p{0};
    for (U i = 1; i*i*i*i <= limit; ++i) p.push_back(p.back()+i*i*i*i);
    K expected = 0, count = 0;
    for (int a = 0, b = 2; b < int(p.size()); ++b) {
        while (p[b]-p[a] > limit) ++a;
        expected += b-a-1;
    }
    std::cout << "Expected " << expected << std::endl;
    int done = 0;
    #pragma omp parallel num_threads(4) reduction(+:count)
    {
        Table t;
        #pragma omp for schedule(dynamic)
        for (int j = 0; j < bands; ++j) {
            count += t.run(p,j);
            #pragma omp critical
            {
                if (++done % 512 == 0) std::cout << done << "/" << bands << std::endl;
            }
        }
    }
    std::cout << "Checked " << count << std::endl;
    return count == expected ? 0 : 2;
}
