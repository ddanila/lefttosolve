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
Integer minimum;
std::vector<Integer> differences;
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
  struct Experiment {
    std::string_view name;
    unsigned depth;
    Integer lower;
    Integer upper;
    std::array<Integer, 3> triple;
  };
  constexpr Experiment experiments[] = {
    {"first", 10, 17497, 3715386, {1871, 3563, 3623}},
    {"second", 10, 17497, 3715386, {2427, 2703, 3316}},
    {"8-first", 8, 22688, 165318, {607, 615, 641}},
    {"8-second", 8, 22688, 165318, {248, 497, 801}},
    {"8-third", 8, 22688, 165318, {344, 380, 911}},
    {"9-first", 9, 22688, 634125, {1135, 1182, 1234}},
    {"9-second", 9, 22688, 634125, {1871, 3563, 3623}},
    {"9-third", 9, 22688, 634125, {2427, 2703, 3316}},
    {"10-extra", 10, 22688, 469297, {1031, 6059, 6144}},
    {"10-near-a", 10, 22688, 265316, {228, 328, 2035}},
    {"10-near-b", 10, 22688, 171250, {304, 404, 3357}},
    {"10-near-c", 10, 22688, 171250, {561, 770, 8095}},
    {"10-near-d", 10, 22688, 171250, {224, 412, 3353}},
    {"10-follow-a", 10, 22688, 107872, {159, 222, 6601}},
    {"10-follow-b", 10, 22688, 107872, {4, 1917, 7537}},
    {"10-follow-c", 10, 22688, 107872, {128, 904, 3749}},
    {"10-follow-d", 10, 22688, 107872, {208, 668, 2825}},
    {"10-follow-e", 10, 22688, 107872, {224, 380, 2187}},
    {"10-follow-f", 10, 22688, 107872, {561, 770, 13267}},
    {"10-front-a", 10, 22688, 66376, {64, 532, 7239}},
    {"10-front-b", 10, 22688, 66376, {148, 800, 2609}},
    {"10-front-c", 10, 22688, 66376, {184, 1495, 11538}},
    {"10-even-a", 10, 22688, 65528, {703, 1031, 6649}},
    {"10-even-b", 10, 22688, 65528, {949, 2041, 2831}},
    {"10-even-c", 10, 22688, 65528, {917, 1245, 3515}},
    {"10-high-0", 10, 22688, 58448, {199, 2618, 4744}},
    {"10-high-1", 10, 22688, 58448, {141, 2237, 6289}},
    {"10-high-2", 10, 22688, 58448, {461, 2123, 6293}},
    {"10-high-3", 10, 22688, 58448, {41, 4013, 4899}},
    {"10-high-4", 10, 22688, 58448, {41, 4013, 4939}},
    {"10-high-5", 10, 22688, 58448, {47, 425, 8948}},
    {"10-high-6", 10, 22688, 58448, {633, 3331, 5507}},
    {"10-high-7", 10, 22688, 58448, {13, 3345, 7130}},
    {"10-high-8", 10, 22688, 58448, {223, 4502, 6489}},
    {"10-high-9", 10, 22688, 58448, {43, 194, 11177}},
    {"10-high-10", 10, 22688, 58448, {43, 194, 11225}},
    {"10-high-11", 10, 22688, 58448, {231, 5111, 6508}},
  };
  const auto experiment = std::find_if(std::begin(experiments), std::end(experiments),
    [choice](const Experiment& candidate) { return candidate.name == choice; });
  if (experiment == std::end(experiments)) return 2;
  minimum = experiment->lower;
  const Integer maximum = experiment->upper;
  differences.resize(maximum - minimum + 2);
  const auto [a, b, c] = experiment->triple;
  explore({{{0,a},{0,b},{0,c},{1,-a-b-c}}}, experiment->depth, minimum, maximum);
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
