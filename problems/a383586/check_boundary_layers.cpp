#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using State = std::array<uint16_t, 4>;
template <unsigned sum>
class StateIndex {
 public:
  StateIndex() : offsets(sum / 4 + 1, std::vector<uint64_t>(sum / 3 + 1)) {
    for (unsigned a = 0; 4*a <= sum; ++a) {
      for (unsigned b = a; a + 3*b <= sum; ++b) {
        offsets[a][b] = size;
        size += (sum-a-b)/2 - b + 1;
      }
    }
  }

  uint64_t operator()(const State& state) const {
    return offsets[state[0]][state[1]] + state[2] - state[1];
  }

  uint64_t count() const {
    return size;
  }

 private:
  std::vector<std::vector<uint64_t>> offsets;
  uint64_t size = 0;
};

template <unsigned sum, unsigned depthLimit>
int verify() {
  const StateIndex<sum> index;
  std::vector<bool> visited(index.count());
  std::vector<State> frontier;
  for (uint16_t b = 0; 3*b <= sum; ++b) {
    for (uint16_t c = b; b + 2U*c <= sum; ++c) {
      State s{0, b, c, uint16_t(sum-b-c)};
      visited[index(s)] = true;
      frontier.push_back(s);
    }
  }
  uint64_t reached = frontier.size();
  std::cout << "Depth 0: " << reached << " / " << index.count() << std::endl;
  for (unsigned depth = 1; depth <= depthLimit; ++depth) {
    std::vector<State> next;
    for (const State& s : frontier) {
      for (unsigned receiver = 0; receiver < 4; ++receiver) {
        if (s[receiver] == 0 || s[receiver] % 2 != 0) continue;
        if (receiver != 0 && s[receiver] == s[receiver-1]) continue;
        for (unsigned donor = 0; donor < 4; ++donor) {
          if (donor == receiver) continue;
          if (donor != 0 && donor-1 != receiver && s[donor] == s[donor-1]) continue;
          State parent = s;
          parent[receiver] /= 2;
          parent[donor] += parent[receiver];
          std::sort(parent.begin(), parent.end());
          const auto key = index(parent);
          if (!visited[key]) {
            visited[key] = true;
            next.push_back(parent);
          }
        }
      }
    }
    reached += next.size();
    std::cout << "Depth " << depth << ": " << reached << " / " << index.count() << std::endl;
    if (reached == index.count()) return depth == depthLimit ? 0 : 1;
    frontier.swap(next);
  }
  return 1;
}


int main(int argc, char** argv) {
  if (argc != 2) return 2;
  const std::string_view depth = argv[1];
  if (depth == "7") return verify<1180, 7>();
  if (depth == "8") return verify<2876, 8>();
  return 2;
}
