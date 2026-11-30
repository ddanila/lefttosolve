#include <algorithm>
#include <array>
#include <cstdint>
#include <string_view>
#include <iostream>
#include <vector>

using Integer = int64_t;
struct Linear {
  Integer slope;
  Integer constant;
};
using State = std::array<Linear, 4>;
constexpr Integer minimum = 17497, maximum = 3715386;
std::vector<Integer> differences(maximum - minimum + 2);
Integer nodes = 0;

Integer floorDiv(Integer numerator, Integer denominator) {
  const auto q = numerator / denominator;
  return q - (numerator % denominator < 0);
}

void mark(Integer low, Integer high) {
  ++differences[low - minimum];
  --differences[high - minimum + 1];
}

void explore(const State& state, unsigned remaining, Integer low, Integer high) {
  ++nodes;
  for (const auto& vessel : state) {
    if (vessel.slope == 0) {
      if (vessel.constant == 0) {
        mark(low, high);
        return;
      }
    } else if (vessel.constant % vessel.slope == 0) {
      const auto root = -vessel.constant / vessel.slope;
      if (low <= root && root <= high) mark(root, root);
    }
  }
  if (remaining == 0) return;
  for (unsigned receiver = 0; receiver < state.size(); ++receiver) {
    for (unsigned donor = 0; donor < state.size(); ++donor) {
      if (receiver == donor) continue;
      const auto a = state[receiver], b = state[donor];
      const Linear gap{b.slope - a.slope, b.constant - a.constant};
      auto childLow = low, childHigh = high;
      if (gap.slope > 0) {
        childLow = std::max(childLow, -floorDiv(gap.constant, gap.slope));
      } else if (gap.slope < 0) {
        childHigh = std::min(childHigh, floorDiv(gap.constant, -gap.slope));
      } else if (gap.constant < 0) {
        continue;
      }
      if (childLow > childHigh) continue;
      State child = state;
      child[receiver] = {2*a.slope, 2*a.constant};
      child[donor] = gap;
      explore(child, remaining - 1, childLow, childHigh);
    }
  }
}

int main(int argc, char** argv) {
  if (argc != 2) return 2;
  const std::string_view choice = argv[1];
  if (choice != "first" && choice != "second") return 2;
  const auto [a, b, c] = choice == "first"
    ? std::array<Integer, 3>{1871, 3563, 3623}
    : std::array<Integer, 3>{2427, 2703, 3316};
  explore({{{0,a},{0,b},{0,c},{1,-a-b-c}}}, 10, minimum, maximum);
  Integer count = 0, active = 0, last = 0, maxRun = 0, run = 0;
  for (Integer s = minimum; s <= maximum; ++s) {
    active += differences[s - minimum];
    if (active > 0) {
      ++count;
      ++run;
      last = s;
      maxRun = std::max(maxRun, run);
      std::cout << s << '\n';
    } else {
      run = 0;
    }
  }
  std::cerr << "nodes " << nodes << " exceptions " << count
            << " last " << last << " maxRun " << maxRun << '\n';
}
