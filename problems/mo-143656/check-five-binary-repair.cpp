// Exhaust the three-core completions with five binary outside triples and one isolated triple.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <queue>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Tri = array<int, 3>;
using Coloring = array<int, 18>;
using Layer = array<array<int, 2>, 3>;
using Layers = array<Layer, 3>;
bool adj(const Tri &a, const Tri &b) {
    for (int d = 0; d < 3; ++d)
        if (a[d] == b[d])
            return true;
    return false;
}
std::uint64_t encode(const Coloring &c) {
    int renaming[6];
    for (int i = 0; i < 6; ++i)
        renaming[c[i]] = i;
    std::uint64_t key = 0;
    for (int i = 6; i < 18; ++i)
        key = key * 6 + renaming[c[i]];
    return key;
}
bool complete(array<int, 6> lists, const array<int, 6> &outside_neighbors, int remaining) {
    if (!remaining)
        return true;
    int i = -1;
    for (int j = 0; j < 6; ++j)
        if ((remaining >> j) & 1)
            if (i < 0 || popcount((unsigned)lists[j]) < popcount((unsigned)lists[i]))
                i = j;
    for (int avail = lists[i]; avail; avail &= avail - 1) {
        int c = avail & -avail;
        auto next = lists;
        for (int j = 0; j < 6; ++j)
            if ((outside_neighbors[i] >> j) & 1)
                next[j] &= ~c;
        if (complete(next, outside_neighbors, remaining ^ (1 << i)))
            return true;
    }
    return false;
}
vector<Layer> layer_options(const array<Tri, 6> &outside, int d) {
    vector<int> s;
    for (int z = 0; z < 3; ++z) {
        int n = 4;
        for (auto t : outside)
            n -= (t[d] == z + 3);
        for (int j = 0; j < n; ++j)
            s.push_back(z + 3);
    }
    vector<Layer> result;
    do {
        if (s[0] < s[1] && s[2] < s[3] && s[4] < s[5])
            result.push_back({{{s[0], s[1]}, {s[2], s[3]}, {s[4], s[5]}}});
    } while (next_permutation(s.begin(), s.end()));
    return result;
}
int main() {
    vector<array<Tri, 6>> examples = {
        {{{3, 3, 3}, {3, 3, 4}, {3, 4, 3}, {3, 4, 4}, {4, 3, 3}, {5, 5, 5}}},
        {{{3, 3, 3}, {3, 3, 4}, {3, 4, 3}, {4, 3, 3}, {4, 4, 4}, {5, 5, 5}}},
        {{{3, 3, 3}, {3, 3, 4}, {3, 4, 3}, {4, 3, 4}, {4, 4, 3}, {5, 5, 5}}}};
    for (int type = 0; type < 3; ++type) {
        auto outside = examples[type];
        set<Layers> completions;
        for (auto a : layer_options(outside, 0))
            for (auto b : layer_options(outside, 1))
                for (auto c : layer_options(outside, 2)) {
                    Layers cur{a, b, c}, best = cur;
                    array<int, 3> p{0, 1, 2};
                    do {
                        Layers s = cur;
                        for (int d = 0; d < 3; ++d)
                            for (int i = 0; i < 3; ++i)
                                s[d][i] = cur[d][p[i]];
                        best = min(best, s);
                    } while (next_permutation(p.begin(), p.end()));
                    completions.insert(best);
                }
        array<int, 5> distance_counts{};
        array<long long, 5> first_counts{};
        int count = 0, coloring_count = 0;
        for (auto layers : completions) {
            vector<Tri> ports;
            for (int i = 0; i < 3; ++i)
                for (int d = 0; d < 3; ++d)
                    for (int a : layers[d][i]) {
                        Tri t{i, i, i};
                        t[d] = a;
                        ports.push_back(t);
                    }
            array<int, 18> port_neighbors{};
            array<int, 6> outside_ports{}, outside_neighbors{};
            for (int a = 0; a < 18; ++a)
                for (int b = 0; b < 18; ++b)
                    if (a != b && adj(ports[a], ports[b]))
                        port_neighbors[a] |= 1 << b;
            for (int a = 0; a < 6; ++a) {
                for (int b = 0; b < 18; ++b)
                    if (adj(outside[a], ports[b]))
                        outside_ports[a] |= 1 << b;
                for (int b = 0; b < 6; ++b)
                    if (a != b && adj(outside[a], outside[b]))
                        outside_neighbors[a] |= 1 << b;
            }
            vector<Coloring> all;
            unordered_map<std::uint64_t, int> index;
            vector<int> dist, parent;
            queue<int> work;
            Coloring state{};
            for (int i = 0; i < 6; ++i)
                state[i] = i;
            auto add = [&](auto &&self, int i) -> void {
                if (i == 18) {
                    auto id = (int)all.size();
                    all.push_back(state);
                    index.emplace(encode(state), id);
                    array<int, 6> avail{};
                    avail.fill(63);
                    for (int j = 0; j < 6; ++j)
                        for (int b = outside_ports[j]; b; b &= b - 1)
                            avail[j] &= ~(1 << state[countr_zero((unsigned)b)]);
                    bool ok = complete(avail, outside_neighbors, 63);
                    dist.push_back(ok ? 0 : -1);
                    parent.push_back(-1);
                    if (ok)
                        work.push(id);
                    return;
                }
                int avail = 63;
                for (int b = port_neighbors[i] & ((1 << i) - 1); b; b &= b - 1)
                    avail &= ~(1 << state[countr_zero((unsigned)b)]);
                for (; avail; avail &= avail - 1) {
                    state[i] = countr_zero((unsigned)avail);
                    self(self, i + 1);
                }
            };
            add(add, 6);
            // Exchanges are involutions. Search backwards from all extendible colorings.
            while (!work.empty()) {
                int v = work.front();
                work.pop();
                auto s = all[v];
                for (int a = 0; a < 6; ++a)
                    for (int b = a + 1; b < 6; ++b) {
                        unsigned rem = 0;
                        for (int j = 0; j < 18; ++j)
                            if (s[j] == a || s[j] == b)
                                rem |= 1u << j;
                        while (rem) {
                            unsigned front = rem & -rem, component = 0;
                            while (front) {
                                int j = countr_zero(front);
                                front &= front - 1;
                                if ((component >> j) & 1)
                                    continue;
                                component |= 1u << j;
                                front |= port_neighbors[j] & rem & ~component;
                            }
                            rem &= ~component;
                            auto next = s;
                            for (unsigned k = component; k; k &= k - 1) {
                                int j = countr_zero(k);
                                next[j] = a + b - s[j];
                            }
                            int w = index.at(encode(next));
                            if (dist[w] < 0) {
                                dist[w] = dist[v] + 1;
                                parent[w] = v;
                                work.push(w);
                            }
                        }
                    }
            }
            for (int d : dist) {
                if (d < 0)
                    distance_counts[4]++;
                else
                    distance_counts[min(d, 3)]++;
            }
            if (count == 0) {
                for (int d : dist)
                    first_counts[d < 0 ? 4 : min(d, 3)]++;
                for (auto row : layers) {
                    for (auto p : row)
                        cout << p[0] - 3 << p[1] - 3 << " ";
                    cout << "/";
                }
                cout << " first histogram";
                for (auto a : first_counts)
                    cout << " " << a;
                cout << "\n";
                auto hit = find(dist.begin(), dist.end(), 2);
                if (hit != dist.end()) {
                    for (int i = hit - dist.begin(); i >= 0; i = parent[i]) {
                        for (int j = 0; j < 18; ++j)
                            cout << all[i][j];
                        cout << " ";
                    }
                    cout << "\n";
                }
            }
            ++count;
            coloring_count += all.size();
        }
        cout << "type " << type + 1 << " completions " << count << " states " << coloring_count
             << " hist";
        for (auto x : distance_counts)
            cout << " " << x;
        cout << "\n";
    }
}
