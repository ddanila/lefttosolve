// Marked-only reservations for the two disjoint outside four-cliques.
// Build with c++ -std=c++17 -O2 check-two-clique-heavy-cores.cpp.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
using Forbidden = std::array<Mask, 2>;
constexpr std::array<std::array<unsigned, 3>, 8> outside{{
    {0, 0, 0}, {0, 1, 1}, {1, 0, 1}, {1, 1, 0},
    {2, 2, 2}, {2, 3, 3}, {3, 2, 3}, {3, 3, 2}
}};

int count(Mask mask) {
    return __builtin_popcount(mask);
}

Mask first_port(Mask mask) {
    return mask & (0u - mask);
}

Mask forbidden(unsigned a, unsigned b) {
    Mask result = 0;
    for (unsigned d = 0; d < 3; ++d)
        result |= (Mask{1} << (4*d + outside[a][d])) | (Mask{1} << (4*d + outside[b][d]));
    return result;
}

bool extend(const Mask* core, unsigned remaining, Mask used_first, Mask used_second) {
    Mask first = *core & ~used_first;
    Mask second = *core & ~used_second;
    if (remaining == 1)
        return first && second && count(first | second) >= 2;
    for (Mask left = first; left; left &= left - 1) {
        Mask a = first_port(left);
        for (Mask right = second & ~a; right; right &= right - 1) {
            Mask b = first_port(right);
            if (extend(core + 1, remaining - 1, used_first | a, used_second | b))
                return true;
        }
    }
    return false;
}

bool verify(const std::vector<Forbidden>& candidates, const Mask* cores, unsigned size) {
    for (const auto& pair : candidates)
        if (extend(cores, size, pair[0], pair[1]))
            return true;
    std::cerr << "No marked reservation for profiles";
    for (unsigned i = 0; i < size; ++i)
        std::cerr << ' ' << cores[i];
    std::cerr << '\n';
    return false;
}

int main() {
    std::vector<Forbidden> candidates;
    for (unsigned a = 0; a < 4; ++a)
        for (unsigned b = 4; b < 8; ++b)
            for (unsigned c = a + 1; c < 4; ++c)
                for (unsigned d = 4; d < 8; ++d)
                    if (b != d)
                        candidates.push_back({forbidden(a, b), forbidden(c, d)});

    std::vector<Mask> heavy, four_or_more, five_or_more;
    for (Mask profile = 1; profile < (Mask{1} << 12); ++profile) {
        if (count(profile) < 3 || count(profile & 15) > 2
                || count((profile >> 4) & 15) > 2 || count(profile >> 8) > 2)
            continue;
        heavy.push_back(profile);
        if (count(profile) >= 4)
            four_or_more.push_back(profile);
        if (count(profile) >= 5)
            five_or_more.push_back(profile);
    }

    std::uint64_t pairs = 0, triples = 0;
    for (std::size_t i = 0; i < heavy.size(); ++i) {
        if (!verify(candidates, &heavy[i], 1))
            return 1;
        for (std::size_t j = i; j < heavy.size(); ++j) {
            if (i == j && count(heavy[i]) == 3)
                continue;
            const Mask cores[] = {heavy[i], heavy[j]};
            if (!verify(candidates, cores, 2))
                return 1;
            ++pairs;
        }
    }
    for (std::size_t i = 0; i < four_or_more.size(); ++i) {
        for (std::size_t j = i; j < four_or_more.size(); ++j) {
            for (std::size_t k = j; k < four_or_more.size(); ++k) {
                const Mask cores[] = {four_or_more[i], four_or_more[j], four_or_more[k]};
                // A marked label has just two core ports.
                if (cores[0] & cores[1] & cores[2])
                    continue;
                if (!verify(candidates, cores, 3))
                    return 1;
                ++triples;
            }
        }
    }
    std::uint64_t quadruples = 0;
    for (std::size_t i = 0; i < five_or_more.size(); ++i) {
        for (std::size_t j = i; j < five_or_more.size(); ++j) {
            Mask a = five_or_more[i], b = five_or_more[j];
            for (std::size_t k = j; k < five_or_more.size(); ++k) {
                Mask c = five_or_more[k];
                if (a & b & c)
                    continue;
                Mask saturated = (a & b) | (a & c) | (b & c);
                for (std::size_t l = k; l < five_or_more.size(); ++l) {
                    Mask d = five_or_more[l];
                    if (d & saturated)
                        continue;
                    const Mask cores[] = {a, b, c, d};
                    if (!verify(candidates, cores, 4))
                        return 1;
                    ++quadruples;
                }
            }
        }
    }
    std::cout << heavy.size() << " single profiles, " << pairs << " pairs, "
              << triples << " triples, " << quadruples << " quadruples\n";
}
