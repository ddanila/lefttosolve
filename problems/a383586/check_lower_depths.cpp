#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

using State = std::array<unsigned,4>;
struct Depths {
  unsigned safe = 0;
  unsigned empty = 11;
};
std::unordered_map<uint64_t, Depths> memo;

bool canEmpty(State s, unsigned depth) {
  std::sort(s.begin(), s.end());
  if (s[0] == 0) return true;
  if (depth == 0) return false;
  if (s[0] == s[1] || s[1] == s[2] || s[2] == s[3]) return true;
  if (depth == 1) return false;
  if (depth == 2) {
    for (unsigned i=0; i<4; ++i) for (unsigned j=i+1; j<4; ++j) {
      const auto doubled = 2*s[i];
      const auto leftover = s[j]-s[i];
      if (doubled == leftover) return true;
      for (unsigned k=0; k<4; ++k)
        if (k != i && k != j && (s[k] == doubled || s[k] == leftover)) return true;
    }
    return false;
  }
  auto key = (uint64_t(s[0]) << 40) | (uint64_t(s[1]) << 20) | s[2];
  const auto saved = memo.find(key);
  if (saved != memo.end()) {
    if (depth <= saved->second.safe) return false;
    if (depth >= saved->second.empty) return true;
  }
  for (unsigned i=0; i<4; ++i) for (unsigned j=i+1; j<4; ++j) {
    auto newState = s;
    newState[i] *= 2;
    newState[j] -= s[i];
    if (canEmpty(newState, depth-1)) {
      memo[key].empty = depth;
      return true;
    }
  }
  memo[key].safe = depth;
  return false;
}

int main(int argc, char** argv) {
  if (argc == 2 && std::string_view(argv[1]) == "10-boundary-witness") {
    constexpr State witness{4079, 4242, 4259, 4916};
    static_assert(witness[0] + witness[1] + witness[2] + witness[3] == 17496);
    assert(!canEmpty(witness, 9));
    assert(canEmpty(witness, 10));
    std::cout << "The witness at total 17496 needs exactly ten moves.\n";
    return 0;
  }
  if (argc < 2 || argc > 3) return 2;
  const std::string_view witnessMode = argc == 3 ? argv[2] : "";
  if (argc == 3 && witnessMode != "8" && witnessMode != "9" && witnessMode != "9-residual" && witnessMode != "10-residual" && witnessMode != "10") return 2;
  std::ifstream input(argv[1]);
  if (!input) return 2;
  if (witnessMode == "9-residual" || witnessMode == "10-residual") {
    const unsigned depth = witnessMode == "9-residual" ? 9 : 10;
    unsigned total;
    State witness;
    unsigned count = 0;
    while (input >> total) {
      if (!(input >> witness[0] >> witness[1] >> witness[2] >> witness[3])) return 2;
      if (total >= (1U << 20)) return 2;
      assert(witness[0]+witness[1]+witness[2]+witness[3] == total);
      memo.clear();
      assert(*std::min_element(witness.begin(), witness.end()) > 0);
      assert(!canEmpty(witness, depth));
      ++count;
    }
    assert(input.eof() && count == (depth == 9 ? 2704 : 1687));
    std::cout << "Checked all " << count << " residual witnesses at depth " << depth << ".\n";
    return 0;
  }
  constexpr std::array<unsigned,8> maxima{3,9,19,39,86,204,472,1180};
  constexpr std::array<unsigned,8> tails{3,43,69,315,676,2204,7597,24659};
  std::vector<State> witnesses(tails.back()+1);
  std::string line;
  while (std::getline(input,line)) {
    if (line.empty() || line[0] < '0' || line[0] > '9') continue;
    const auto semi = line.find(';');
    const unsigned total = std::stoul(line.substr(0,semi));
    if (total >= witnesses.size()) break;
    const auto start = line.find('(');
    if (start == std::string::npos) return 2;
    for (auto& ch : line) if (ch=='(' || ch==')' || ch==',') ch=' ';
    std::istringstream coords(line.substr(start));
    auto& w = witnesses[total];
    if (!(coords >> w[0] >> w[1] >> w[2] >> w[3])) return 2;
    assert(w[0]+w[1]+w[2]+w[3] == total);
  }
  if (!witnessMode.empty()) {
    const unsigned depth = witnessMode == "8" ? 8 : witnessMode == "9" ? 9 : 10;
    if (depth == 8) {
      memo.clear();
      assert(!canEmpty({23,886,948,29984-1857},8));
    }
    const unsigned first = depth == 8 ? 2877 : depth == 9 ? 6881 : 17497;
    for (unsigned total=first; total<=22687; ++total) {
      memo.clear();
      assert(witnesses[total][0] != 0 && !canEmpty(witnesses[total],depth));
      if (total % 1000 == 0) std::cout << "Checked through " << total << std::endl;
    }
    std::cout << "Depth " << depth << ": witnesses checked from " << first << " through 22687.\n";
    return 0;
  }
  for (unsigned depth=1; depth<maxima.size(); ++depth) {
    const auto total = maxima[depth];
    memo.clear();
    assert(!canEmpty(witnesses[total],depth-1));
    unsigned count=0;
    for (unsigned a=0; 4*a<=total; ++a)
      for (unsigned b=a; a+3*b<=total; ++b)
        for (unsigned c=b; a+b+2*c<=total; ++c) {
          const State s{a,b,c,total-a-b-c};
          assert(canEmpty(s,depth));
          ++count;
        }
    for (unsigned sum=total+1; sum<=tails[depth]; ++sum) {
      memo.clear();
      if (witnesses[sum][0] != 0) {
        assert(!canEmpty(witnesses[sum],depth));
      } else {
        if (depth != 7 || sum <= 22687) return 2;
        const State first{155,184,190,sum-529};
        const State second{147,228,268,sum-643};
        if (canEmpty(first,depth) && canEmpty(second,depth)) {
          std::cerr << "Need another witness at " << sum << std::endl;
          return 1;
        }
      }
    }
    std::cout << "Depth " << depth << ": checked " << count << " states at " << total
              << " and witnesses through " << tails[depth] << std::endl;
  }
}
