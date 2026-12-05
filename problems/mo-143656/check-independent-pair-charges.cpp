#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

constexpr int scale = 360;
constexpr int outside_count = 6;
constexpr int pair_count = 15;

struct Profile {
    std::array<int, outside_count> exposure{};
    std::array<int, pair_count> charge{};
    int allowance = 0;
};

Profile make_profile(const std::array<int, outside_count>& exposure) {
    Profile profile;
    profile.exposure = exposure;
    int total = 0;
    for (int count : exposure) {
        total += count;
    }
    const int neutral_ports = 6 - total;
    int excess = 0;
    int index = 0;
    for (int i = 0; i < outside_count; ++i) {
        for (int j = i + 1; j < outside_count; ++j) {
            const int count = exposure[i] + exposure[j];
            const int quota = std::max(0, 3 - count);
            excess += std::max(0, count - 3);
            profile.charge[index++] =
                scale / 4 - scale * std::min(neutral_ports, quota) / neutral_ports;
        }
    }
    profile.allowance = (scale * 5 * total / 6 - scale * excess) / neutral_ports;
    return profile;
}

void check_label(const std::array<const Profile*, 4>& neighbors, int heavy_count,
                 int& maximum, long long& checked) {
    for (int i = 0; i < outside_count; ++i) {
        int uses = 0;
        for (const Profile* profile : neighbors) {
            uses += profile->exposure[i];
        }
        if (uses > 9) {
            return;
        }
    }
    ++checked;
    int difference = 0;
    for (const Profile* profile : neighbors) {
        difference -= profile->allowance;
    }
    for (int i = 0; i < pair_count; ++i) {
        int charge = 0;
        for (const Profile* profile : neighbors) {
            charge += profile->charge[i];
        }
        difference += std::max(0, charge);
    }
    maximum = std::max(maximum, difference);
    const bool equality_allowed =
        heavy_count == 3 && neighbors[0] == neighbors[1] &&
        neighbors[0] == neighbors[2] &&
        neighbors[3]->exposure == std::array<int, outside_count>{};
    if (difference > 0 || (difference == 0 && !equality_allowed)) {
        std::cerr << "Unexpected charge bound or equality pattern\n";
        std::exit(1);
    }
}

void enumerate_labels(const std::array<Profile, outside_count>& heavy,
                      const std::vector<Profile>& light, int heavy_count, int position,
                      std::size_t first, std::array<const Profile*, 4>& neighbors,
                      int& maximum, long long& checked) {
    if (position == 4) {
        check_label(neighbors, heavy_count, maximum, checked);
        return;
    }
    if (position < heavy_count) {
        // Relabel outside vertices so the first heavy profile is for vertex zero.
        const std::size_t limit = position == 0 ? 1 : heavy.size();
        for (std::size_t i = first; i < limit; ++i) {
            neighbors[position] = &heavy[i];
            enumerate_labels(heavy, light, heavy_count, position + 1,
                             position + 1 == heavy_count ? 0 : i,
                             neighbors, maximum, checked);
        }
    } else {
        for (std::size_t i = first; i < light.size(); ++i) {
            neighbors[position] = &light[i];
            enumerate_labels(heavy, light, heavy_count, position + 1, i,
                             neighbors, maximum, checked);
        }
    }
}

int main() {
    std::vector<Profile> light;
    for (int mask = 0; mask < 729; ++mask) {
        std::array<int, outside_count> exposure{};
        int total = 0;
        int digits = mask;
        for (int& count : exposure) {
            count = digits % 3;
            digits /= 3;
            total += count;
        }
        if (total < 6) {
            light.push_back(make_profile(exposure));
        }
    }
    std::array<Profile, outside_count> heavy{};
    for (int i = 0; i < outside_count; ++i) {
        std::array<int, outside_count> exposure{};
        exposure[i] = 3;
        heavy[i] = make_profile(exposure);
    }
    for (int count = 1; count <= 4; ++count) {
        int maximum = std::numeric_limits<int>::min();
        long long checked = 0;
        std::array<const Profile*, 4> neighbors{};
        enumerate_labels(heavy, light, count, 0, 0, neighbors, maximum, checked);
        std::cout << count << " concentrated neighbors, " << checked
                  << " profiles, maximum difference " << maximum << "/" << scale << "\n";
    }
}
