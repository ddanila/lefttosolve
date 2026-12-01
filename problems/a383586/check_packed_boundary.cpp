#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using State = std::array<unsigned,4>;

void sortState(State& s) {
  if (s[1] < s[0]) std::swap(s[1],s[0]);
  if (s[3] < s[2]) std::swap(s[3],s[2]);
  if (s[2] < s[0]) std::swap(s[2],s[0]);
  if (s[3] < s[1]) std::swap(s[3],s[1]);
  if (s[2] < s[1]) std::swap(s[2],s[1]);
}

template <unsigned sum, unsigned depthLimit>
int verify() {
  std::vector<std::vector<uint64_t>> offsets(sum/4+1, std::vector<uint64_t>(sum/3+1));
  uint64_t count=0;
  for (unsigned a=0; 4*a<=sum; ++a)
    for (unsigned b=a; a+3*b<=sum; ++b) {
      offsets[a][b]=count;
      count+=(sum-a-b)/2-b+1;
    }
  const uint64_t zeroCount=offsets[1][1];
  const auto words=(count+63)/64;
  // The bitplanes encode unseen 00, old 11, current 01, and next 10.
  std::vector<uint64_t> low(words), high(words);
  for (uint64_t rank=0; rank<zeroCount; ++rank) low[rank/64] |= 1ULL<<(rank%64);
  uint64_t reached=zeroCount;
  std::cout << "Depth 0: " << reached << " / " << count << std::endl;
  for (unsigned depth=1; depth<=depthLimit; ++depth) {
    uint64_t added=0;
    for (unsigned a=0; 4*a<=sum; ++a) {
      for (unsigned b=a; a+3*b<=sum; ++b) {
        const auto base=offsets[a][b];
        const auto end=base+(sum-a-b)/2-b+1;
        for (auto word=base/64; word<=(end-1)/64; ++word) {
          auto bits=low[word]&~high[word];
          if (word==base/64) bits &= ~0ULL<<(base%64);
          if (word==(end-1)/64 && end%64) bits &= (1ULL<<(end%64))-1;
          while (bits) {
            const unsigned c=b+word*64+std::countr_zero(bits)-base;
            bits&=bits-1;
            const State s{a,b,c,sum-a-b-c};
            for (unsigned receiver=0; receiver<4; ++receiver) {
              if (s[receiver]==0 || s[receiver]%2 || (receiver&&s[receiver]==s[receiver-1])) continue;
              for (unsigned donor=0; donor<4; ++donor) {
                if (donor==receiver || (donor&&donor-1!=receiver&&s[donor]==s[donor-1])) continue;
                State parent=s;
                parent[receiver]/=2;
                parent[donor]+=parent[receiver];
                sortState(parent);
                const auto rank=offsets[parent[0]][parent[1]]+parent[2]-parent[1];
                const auto block=rank/64;
                const uint64_t bit=1ULL<<(rank%64);
                if ((low[block]|high[block])&bit) continue;
                high[block]|=bit;
                ++added;
              }
            }
          }
        }
      }
    }
    reached+=added;
    std::cout << "Depth " << depth << ": " << reached << " / " << count << std::endl;
    if (reached==count) return depth==depthLimit ? 0 : 1;
    // Retire the current layer and promote the newly discovered states.
    for (uint64_t word=0; word<words; ++word) {
      const auto oldLow=low[word];
      low[word]|=high[word];
      high[word]=oldLow;
    }
  }
  // At this point any remaining 00 state needs more than depthLimit moves.
  for (unsigned a=0; 4*a<=sum; ++a) {
    for (unsigned b=a; a+3*b<=sum; ++b) {
      for (unsigned c=b; a+b+2*c<=sum; ++c) {
        const auto rank=offsets[a][b]+c-b;
        if ((low[rank/64]|high[rank/64])&(1ULL<<(rank%64))) continue;
        std::cout << "Unreached: " << a << ' ' << b << ' ' << c << ' '
                  << sum-a-b-c << std::endl;
        return 1;
      }
    }
  }
  return 1;
}


int main(int argc, char** argv) {
  if (argc != 2) return 2;
  const std::string_view depth = argv[1];
  if (depth == "7") return verify<1180, 7>();
  if (depth == "9") return verify<6880, 9>();
  if (depth == "22688") return verify<22688, 10>();
  if (depth == "10") return verify<17496, 10>();
  return 2;
}
