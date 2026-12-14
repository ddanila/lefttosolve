// Search for periodic orbits in the independent-counter model of OEIS A309782.
// Compile with g++ -O3 -fopenmp -std=c++20 orbits.cpp. Arguments: max symbols, node cap per set. Optional: exact period and minimum size, or --low, or --density.
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
using Mask = unsigned;
constexpr int base(int i) { return i < 9 ? i : 0; } // symbols are zero-based
constexpr Mask digits = 1023;
constexpr Mask low = 511;
constexpr Mask bit(int i) { return 1u << i; }
constexpr int depth_limit = 1024;
struct Search {
  Mask support;
  std::uint64_t cap, nodes = 0;
  int phase[18] = {};
  int longest = 0;

  // For a fixed (request, emitted digit), possible following requests.
  Mask nexts[18][10] = {};
  Mask choices_at[18][18] = {};
  Mask needs_self[18] = {};

  // Every occurrence of a emitting d-1 forces another a when its only
  // possible successor is a. This accounts for ALL visits emitting d,
  // by cyclicity. Their following request is then fixed too.
  bool propagate(Mask required) {
    for (Mask as=required; as; as &= as-1) {
      int a=std::countr_zero(as);
      for (int d=0; d<10; ++d)
        nexts[a][d] = support & (digits << base(a)) &
          (((support >> d) & low) | ((support & bit(d)) ? ~low : 0u));
    }
    bool changed;
    do {
      changed=false;
      for (Mask as=required; as; as &= as-1) {
        int a=std::countr_zero(as);
        for (int d=0; d<10; ++d) {
          auto &bs=nexts[a][d];
          if (nexts[a][(d+9)%10] == bit(a)) {
            needs_self[a] |= bit(d);
            Mask forced = bit(base(a)+(d+9)%10);
            if (bs != forced) { bs &= forced; changed=true; }
          }
          if ((bs & bit(a)) && !(nexts[a][(d+1)%10] & bit(base(a)+d))) {
            bs ^= bit(a);
            changed=true;
          }
          if (!bs) return false;
        }
      }
    } while (changed);
    for (int a=0; a<18; ++a)
      for (int d=0; d<10; ++d)
        for (Mask bs=nexts[a][d]; bs; bs &= bs-1)
          choices_at[a][std::countr_zero(bs)] |= bit(d);
    return true;
  }

  // Return true for an unresolved branch, including either cutoff.
  template<bool prune> bool walk(int a, int b, int depth, int prev) {
    if (++nodes > cap || depth >= depth_limit) return true;
    if (depth > longest) longest = depth;
    int old = phase[a]; // 0 is unknown, otherwise 1 + the next emitted digit
    Mask choices = (support >> base(b)) & digits;
    if constexpr (prune) choices = choices_at[a][b] & (prev == a ? digits : ~needs_self[a]);
    if (old) choices &= bit(old-1);
    for (; choices; choices &= choices-1) {
      int d = std::countr_zero(choices);
      phase[a] = (d+1)%10 + 1;
      if (walk<prune>(b,base(b)+d,depth+1,a)) return true;
    }
    phase[a] = old;
    return false;
  }

  template<bool prune> bool unresolved(Mask required) {
    if constexpr (prune) if (!propagate(required)) return false;
    // Every symbol on a cycle emits each digit. Choose a required
    // (symbol, digit) pair with as few possible next symbols as possible.
    int first = -1, digit = -1, count = 19;
    Mask seconds = 0;
    for (Mask as = required; as; as &= as-1) {
      int a = std::countr_zero(as);
      Mask next = support & (digits << base(a));
      for (int d=0; d<10; ++d) {
        Mask bs = next & (((support >> d) & low) |
                            ((support & bit(d)) ? ~low : 0u));
        if constexpr (prune) bs = nexts[a][d];
        int size = std::popcount(bs);
        if (!size) return false;
        if (size < count) {
          first = a; digit = d; count = size; seconds = bs;
        }
      }
    }
    phase[first] = (digit+1)%10 + 1;
    for (; seconds; seconds &= seconds-1) {
      int b = std::countr_zero(seconds);
      if (walk<prune>(b,base(b)+digit,1,first)) return true;
    }
    return false;
  }
};

// Distribute additional blocks of ten visits among the symbols.
// The first nonzero weight is 9. Repeat choices are allowed.
bool possible(Mask weights, int extra, int need) {
  if (need == 0) return true; // allow unused blocks, a safe relaxation
  if (need < 9 || need > 17*extra) return false;
  for (; weights; weights &= weights-1) {
    int w = std::countr_zero(weights);
    if (possible(weights, extra-1, need-w)) return true;
  }
  return false;
}

// Exact one-digit set. At a visit to its largest element M with
// emitted digit d-1, missing d forces another M immediately.
bool peak_possible(Mask singles) {
  int m = std::bit_width(singles);
  if (m < 8) return false;
  if (!(singles & bit(0)) && (m != 9 || !(singles & bit(2)))) return false;
  for (int d=2; d<=8; ++d) {
    if (singles & bit(d-1)) continue;
    if (m+d-1 <= 9 || !(singles & bit(d))) return false;
  }
  return true;
}

int main(int argc, char **argv) {
  if (argc < 3 || argc > 5) return 2;
  int max_size = std::atoi(argv[1]);
  auto cap = std::strtoull(argv[2],nullptr,10);
  if (max_size < 1 || max_size > 17 || cap == 0) return 2;
  bool by_low = argc == 4 && std::string_view(argv[3]) == "--low";
  bool density = argc == 4 && std::string_view(argv[3]) == "--density";
  if (by_low && max_size > 8) return 2;
  int period = argc >= 4 && !by_low && !density ? std::atoi(argv[3]) : 0;
  if (argc >= 4 && !by_low && !density && (period < 10 || period % 10 || period > 180)) return 2;
  int min_size = density ? 12 : argc == 5 ? std::atoi(argv[4]) : 1;
  if (min_size < 1 || min_size > max_size) return 2;
  for (int n=min_size; n<=max_size; ++n) {
    int tested=0, branched=0, unknown=0, depth=0;
    std::uint64_t total=0;
    #ifdef _OPENMP
    #pragma omp parallel for num_threads(4) schedule(dynamic,1) reduction(+:tested,branched,unknown,total) reduction(max:depth)
    #endif
    for (Mask required=1; required<bit(18); ++required) {
      if ((required & low)==low || std::popcount(required)!=n) continue;
      if (density) {
        int r=std::popcount(required & low);
        if ((required & 3) || r<6 || !peak_possible(required & low)) continue;
      }
      Mask s = required;
      if (by_low) {
        if (required & ~low || !peak_possible(required)) continue;
        // Exact set of single-digit requests, optional two-digit ones.
        // No sum exceeds the largest first digit plus nine.
        s |= (bit(std::bit_width(required)+9)-1) & ~low;
      }
      if (period) {
        if (!peak_possible(s & low)) continue;
        // Each used symbol occurs 10*c times with c >= 1. Each ten visits
        // emit 45 in total. Telescoping the recurrence requires
        // sum(c_i * (i-base(i))) = 45*period/100.
        int extra = period/10 - n;
        if (extra < 0 || 45*period%100) continue;
        int need = 45*period/100;
        for (Mask t=s; t; t&=t-1) {
          int i=std::countr_zero(t);
          need -= i-base(i);
        }
        if (!possible(s & ~low, extra, need)) continue;
      }
      ++tested;
      Search search{s,cap};
      if ((density || period) ? search.unresolved<true>(required) : search.unresolved<false>(required)) {
        ++unknown;
        #ifdef _OPENMP
        #pragma omp critical
        #endif
        std::cerr << "unresolved mask " << required << '\n';
      }
      if (search.nodes) ++branched;
      total += search.nodes;
      if (search.longest > depth) depth = search.longest;
    }
    std::cout << n << " tested=" << tested << " branched=" << branched
              << " unknown=" << unknown << " nodes=" << total
              << " max_depth=" << depth << std::endl;
    if (unknown) return 1;
  }
}
