#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

static unsigned edge(int a, int b) {
  if (a > b) std::swap(a, b);
  return static_cast<unsigned>(b * (b - 1) / 2 + a);
}

// Direct inclusion–exclusion, independently of addition–contraction.
static std::vector<int> linearCoefficients(int n) {
  std::vector<std::pair<int, int>> edges;
  for (int b = 1; b < n; ++b)
    for (int a = 0; a < b; ++a)
      edges.emplace_back(a, b);
  std::vector<int> coefficients(1u << edges.size());
  for (unsigned mask = 0; mask < coefficients.size(); ++mask) {
    std::vector<int> parent(n);
    std::iota(parent.begin(), parent.end(), 0);
    auto root = [&](int v) {
      while (parent[v] != v) v = parent[v];
      return v;
    };
    int components = n;
    for (unsigned bits = mask; bits; bits &= bits - 1) {
      auto [x, y] = edges[std::countr_zero(bits)];
      int a = root(x), b = root(y);
      if (a != b) {
        parent[a] = b;
        --components;
      }
    }
    if (components == 1) coefficients[mask] = std::popcount(mask) % 2 ? -1 : 1;
  }
  for (unsigned i = 0; i < edges.size(); ++i)
    for (unsigned mask = 0; mask < coefficients.size(); ++mask)
      if (mask & (1u << i)) coefficients[mask] += coefficients[mask ^ (1u << i)];
  return coefficients;
}

static unsigned contract(int n, unsigned mask, int u, int v) {
  auto collapse = [&](int x) {
    if (x == v) return u;
    return x - (x > v);
  };
  unsigned result = 0;
  for (int b = 1; b < n; ++b)
    for (int a = 0; a < b; ++a)
      if (mask & (1u << edge(a, b))) {
        int x = collapse(a), y = collapse(b);
        assert(x != y);
        result |= 1u << edge(x, y);
      }
  return result;
}

int main() {
  std::vector<unsigned> previous{0};
  std::vector<int> previousOrbit{0}, previousCoefficients{0};
  std::cout << "0 1 0 1\n0\n\n0\n";
  const int expected[]{1, 1, 2, 3, 6, 13, 38, 122};
  for (int n = 1; n <= 7; ++n) {
    auto edgeCount = static_cast<unsigned>(n * (n - 1) / 2);
    auto oldEdgeCount = edgeCount - (n - 1);
    std::vector<unsigned> reps, references;
    // The lower thirteen bits record the lexicographic permutation index.
    std::vector<int> orbit(1u << edgeCount, -1);
    std::vector<std::vector<unsigned>> permutationEdges;
    std::vector<int> p(n);
    std::iota(p.begin(), p.end(), 0);
    do {
      std::vector<unsigned> edges;
      for (int b = 1; b < n; ++b)
        for (int a = 0; a < b; ++a)
          edges.push_back(1u << edge(p[a], p[b]));
      permutationEdges.push_back(std::move(edges));
    } while (std::next_permutation(p.begin(), p.end()));
    for (unsigned old : previous) {
      for (unsigned incident = 0; incident < (1u << (n - 1)); ++incident) {
        unsigned mask = old | (incident << oldEdgeCount);
        if (orbit[mask] < 0) {
          const auto index = static_cast<unsigned>(reps.size());
          reps.push_back(mask);
          for (unsigned t = 0; t < permutationEdges.size(); ++t) {
            unsigned image = 0;
            for (unsigned e = 0; e < edgeCount; ++e)
              if ((mask >> e) & 1u) image |= permutationEdges[t][e];
            orbit[image] = (index << 13) | t;
          }
        }
        references.push_back(static_cast<unsigned>(orbit[mask]));
      }
    }
    assert(std::find(orbit.begin(), orbit.end(), -1) == orbit.end());
    auto coefficients = linearCoefficients(n);
    std::set<int> distinct(coefficients.begin(), coefficients.end());
    assert(distinct.size() == static_cast<unsigned>(expected[n]));
    std::set<int> representativeValues;
    for (auto mask : reps) representativeValues.insert(coefficients[mask]);
    assert(representativeValues == distinct);

    std::cout << n << ' ' << reps.size() << ' ' << references.size() << ' '
              << distinct.size() << '\n';
    for (auto mask : reps) std::cout << mask << ' ';
    std::cout << '\n';
    for (auto reference : references) std::cout << reference << ' ';
    std::cout << '\n';
    for (auto mask : reps) std::cout << coefficients[mask] << ' ';
    std::cout << '\n';
    for (auto mask : reps) {
      auto absent = (static_cast<unsigned>(orbit.size()) - 1) ^ mask;
      if (absent == 0) continue;
      auto missing = static_cast<unsigned>(std::countr_zero(absent));
      int v = 1;
      while (edge(v - 1, v) < missing) ++v;
      int u = static_cast<int>(missing - edge(0, v));
      auto added = mask | (1u << missing);
      auto contracted = contract(n, mask, u, v);
      assert(coefficients[mask] == coefficients[added] + previousCoefficients[contracted]);
      auto addedWitness = static_cast<unsigned>(orbit[added]);
      auto contractedWitness = static_cast<unsigned>(previousOrbit[contracted]);
      assert(coefficients[reps[addedWitness >> 13]] == coefficients[added]);
      assert(previousCoefficients[previous[contractedWitness >> 13]] == previousCoefficients[contracted]);
      std::cout << u << ' ' << v << ' ' << addedWitness << ' ' << contractedWitness << '\n';
    }
    previous = std::move(reps);
    previousOrbit = std::move(orbit);
    previousCoefficients = std::move(coefficients);
  }
}
