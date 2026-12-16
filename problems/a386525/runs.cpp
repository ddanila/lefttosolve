// g++ -O3 -march=native -fopenmp runs.cpp -o runs
#include <algorithm>
#include <atomic>
#include <string>
#include <cstdint>
#include <iostream>
#include <vector>

using U = uint64_t;
constexpr U chunk = 1 << 19;
constexpr U overlap = 64;
constexpr U limit = U(1) << 37;

int main(int argc, char **argv) {
    // Optional inclusive range, e.g. resume 64 areas before an earlier cutoff.
    const U lo = argc == 3 ? std::stoull(argv[1]) : 1;
    const U hi = argc == 3 ? std::stoull(argv[2]) : limit;
    if ((argc != 1 && argc != 3) || lo == 0 || lo > hi || hi > limit) return 1;
    std::atomic<bool> found{false};
    unsigned record = 0;
    #pragma omp parallel num_threads(4)
    {
        std::vector<uint32_t> d(chunk + overlap);
        #pragma omp for ordered schedule(dynamic, 1)
        for (U start = lo; start <= hi; start += chunk) {
            if (found.load()) continue;
            U end = std::min(start + chunk + overlap, hi + 1);
            std::fill(d.begin(), d.end(), 1);
            // The final write is the largest divisor at most sqrt(m).
            for (U a = 2; a*a < end; ++a) {
                U first = std::max(a*a, ((start+a-1)/a)*a);
                for (U i = first-start; i < end-start; i += a) d[i] = a;
            }
            unsigned len = 1;
            U firsts[overlap+1] = {};
            firsts[1] = start;
            for (U i = 1; i < end-start; ++i) {
                U b = d[i];
                if (b > d[i-1] && b*b != start+i) ++len;
                else len = 1;
                if (len <= overlap && !firsts[len]) firsts[len] = start+i+1-len;
            }
            #pragma omp ordered
            {
                while (record < 14 && firsts[record+1]) {
                    ++record;
                    std::cout << record << ' ' << firsts[record] << std::endl;
                }
                if (record == 14) found.store(true);
                if ((start-lo) % (1<<30) == 0) std::cerr << start << std::endl;
            }
        }
    }
}
