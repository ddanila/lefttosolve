// Marked-only reservations for the two disjoint outside four-cliques.
// Build with c++ -std=c++17 -O2 check-two-clique-heavy-cores.cpp.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string_view>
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

bool has_reservation(const std::vector<Forbidden>& candidates, const Mask* cores, unsigned size) {
    for (const auto& pair : candidates)
        if (extend(cores, size, pair[0], pair[1]))
            return true;
    return false;
}

bool verify(const std::vector<Forbidden>& candidates, const Mask* cores, unsigned size) {
    if (has_reservation(candidates, cores, size))
        return true;
    std::cerr << "No marked reservation for profiles";
    for (unsigned i = 0; i < size; ++i)
        std::cerr << ' ' << cores[i];
    std::cerr << '\n';
    return false;
}

// Permute layers, swap the four-cliques, and flip two layer bits
// within either clique. All these operations preserve the triples.
Mask orbit_floor(Mask profile) {
    constexpr std::array<unsigned, 4> flips = {0, 3, 5, 6};
    std::array<unsigned, 3> coordinates = {0, 1, 2};
    Mask best = profile;
    do {
        for (unsigned left : flips) {
            for (unsigned right : flips) {
                for (unsigned swap = 0; swap < 2; ++swap) {
                    Mask image = 0;
                    for (unsigned d = 0; d < 3; ++d) {
                        for (unsigned label = 0; label < 4; ++label) {
                            if (!(profile & (Mask{1} << (4*d + label))))
                                continue;
                            unsigned side = label/2;
                            unsigned flip = ((side ? right : left) >> d) & 1;
                            unsigned mapped = 2*(side ^ swap) + ((label%2) ^ flip);
                            image |= Mask{1} << (4*coordinates[d] + mapped);
                        }
                    }
                    best = std::min(best, image);
                }
            }
        }
    } while (std::next_permutation(coordinates.begin(), coordinates.end()));
    return best;
}

bool orbit_minimum(Mask profile) {
    return orbit_floor(profile) == profile;
}

bool check_five(const std::vector<Forbidden>& candidates,
                const std::vector<Mask>& three_ports, const std::vector<Mask>& four_or_more,
                unsigned larger_cores) {
    std::array<Mask, 5> chosen{};
    std::uint64_t nodes = 0;
    auto visit = [&](auto&& recurse, unsigned depth, std::size_t start, Mask once, Mask twice) -> bool {
        ++nodes;
        if (depth == chosen.size()) {
            std::cerr << "No three-core reservation for five profiles";
            for (Mask profile : chosen)
                std::cerr << ' ' << profile;
            std::cerr << '\n';
            return false;
        }
        const auto& types = depth < larger_cores ? four_or_more : three_ports;
        for (std::size_t i = start; i < types.size(); ++i) {
            Mask profile = types[i];
            if (profile & twice)
                continue;
            bool reserved = false;
            for (unsigned a = 0; a < depth && !reserved; ++a) {
                for (unsigned b = a + 1; b < depth && !reserved; ++b) {
                    unsigned larger = (a < larger_cores) + (b < larger_cores) + (depth < larger_cores);
                    if (larger != larger_cores)
                        continue;
                    const Mask cores[] = {chosen[a], chosen[b], profile};
                    reserved = has_reservation(candidates, cores, 3);
                }
            }
            if (reserved)
                continue;
            chosen[depth] = profile;
            std::size_t next = depth + 1 == larger_cores ? 0 : i;
            if (!recurse(recurse, depth + 1, next, once | profile, twice | (once & profile)))
                return false;
        }
        return true;
    };
    if (!visit(visit, 0, 0, 0, 0))
        return false;
    std::cout << "Five cores with " << larger_cores << " larger types: " << nodes << " search nodes\n";
    return true;
}

// Reserve both colors on three cores. On the fourth, it suffices to
// find one marked port that either of those colors can use.
bool extend_with_extra(const Mask* core, unsigned remaining,
                       Mask used_first, Mask used_second, Mask extra) {
    if (!remaining)
        return bool(extra & ~(used_first & used_second));
    for (Mask left = *core & ~used_first; left; left &= left - 1) {
        Mask a = first_port(left);
        for (Mask right = *core & ~(used_second | a); right; right &= right - 1) {
            Mask b = first_port(right);
            if (extend_with_extra(core + 1, remaining - 1,
                                  used_first | a, used_second | b, extra))
                return true;
        }
    }
    return false;
}

bool repaired_four(const std::vector<Forbidden>& candidates, const Mask* four) {
    for (unsigned omit = 0; omit < 4; ++omit) {
        if (count(four[omit]) != 3)
            continue;
        Mask cores[3];
        unsigned next = 0;
        for (unsigned j = 0; j < 4; ++j)
            if (j != omit)
                cores[next++] = four[j];
        for (const auto& pair : candidates)
            if (extend_with_extra(cores, 3, pair[0], pair[1], four[omit]))
                return true;
    }
    return false;
}

bool check_six(const std::vector<Forbidden>& candidates,
                const std::vector<Mask>& three_ports, const std::vector<Mask>& four_or_more,
                unsigned larger_cores) {
    std::array<Mask, 6> chosen{};
    std::uint64_t nodes = 0;
    auto visit = [&](auto&& recurse, unsigned depth, std::size_t start, Mask once, Mask twice) -> bool {
        ++nodes;
        if (depth == chosen.size()) {
            std::cerr << "No reservation or single-port repair for six profiles";
            for (Mask profile : chosen)
                std::cerr << ' ' << profile;
            std::cerr << '\n';
            return false;
        }
        const auto& types = depth < larger_cores ? four_or_more : three_ports;
        for (std::size_t i = start; i < types.size(); ++i) {
            Mask profile = types[i];
            if ((depth == 0 && !orbit_minimum(profile)) || (profile & twice))
                continue;
            bool reserved = false;
            for (unsigned a = 0; a < depth && !reserved; ++a) {
                for (unsigned b = a + 1; b < depth && !reserved; ++b) {
                    for (unsigned c = b + 1; c < depth && !reserved; ++c) {
                        unsigned larger = (a < larger_cores) + (b < larger_cores)
                            + (c < larger_cores) + (depth < larger_cores);
                        if (larger != larger_cores)
                            continue;
                        const Mask cores[] = {chosen[a], chosen[b], chosen[c], profile};
                        reserved = has_reservation(candidates, cores, 4) || repaired_four(candidates, cores);
                    }
                }
            }
            if (reserved)
                continue;
            chosen[depth] = profile;
            std::size_t next = depth + 1 == larger_cores ? 0 : i;
            if (!recurse(recurse, depth + 1, next, once | profile, twice | (once & profile)))
                return false;
        }
        return true;
    };
    if (!visit(visit, 0, 0, 0, 0))
        return false;
    std::cout << "Six cores with " << larger_cores << " larger types: " << nodes << " search nodes\n";
    return true;
}

constexpr Mask all_labels = (Mask{1} << 12) - 1;

bool extend_with_two(const Mask* core, unsigned remaining,
                     Mask used_first, Mask used_second, Mask extra_first, Mask extra_second) {
    if (!remaining)
        return true;
    for (Mask left = *core & ~used_first; left; left &= left - 1) {
        Mask a = first_port(left);
        if (!(extra_first & ~(used_first | a)))
            continue;
        for (Mask right = *core & ~(used_second | a); right; right &= right - 1) {
            Mask b = first_port(right);
            if ((extra_second & ~(used_second | b))
                    && extend_with_two(core + 1, remaining - 1, used_first | a,
                                       used_second | b, extra_first, extra_second))
                return true;
        }
    }
    return false;
}

bool repaired_six(const std::vector<Forbidden>& candidates, const std::vector<Mask>& profiles) {
    for (unsigned first = 0; first < 6; ++first) {
        for (unsigned second = first + 1; second < 6; ++second) {
            if (count(profiles[first]) + count(profiles[second]) > 8)
                continue;
            Mask reserved[4];
            unsigned n = 0;
            for (unsigned i = 0; i < 6; ++i)
                if (i != first && i != second)
                    reserved[n++] = profiles[i];
            for (const auto& pair : candidates) {
                if (extend_with_two(reserved, 4, pair[0], pair[1], profiles[first], profiles[second])
                        || extend_with_two(reserved, 4, pair[0], pair[1], profiles[second], profiles[first]))
                    return true;
            }
        }
    }
    return false;
}

std::vector<std::vector<Mask>> component_types(Mask labels, const std::vector<Mask>& four_ports) {
    std::vector<Mask> types;
    for (Mask profile : four_ports)
        if (!(profile & ~labels))
            types.push_back(profile);
    std::vector<std::vector<Mask>> result;
    std::vector<Mask> chosen;
    auto visit = [&](auto&& recurse, std::size_t start, Mask once, Mask twice) -> void {
        if (twice == labels) {
            result.push_back(chosen);
            return;
        }
        for (std::size_t i = start; i < types.size(); ++i) {
            Mask profile = types[i];
            if (profile & twice)
                continue;
            chosen.push_back(profile);
            recurse(recurse, i, once | profile, twice | (once & profile));
            chosen.pop_back();
        }
    };
    visit(visit, 0, 0, 0);
    return result;
}

bool check_disconnected(const std::vector<Forbidden>& candidates, const std::vector<Mask>& four_ports) {
    std::uint64_t cases_two = 0, cases_three = 0;
    for (Mask labels = 1; labels < all_labels; ++labels) {
        int size = count(labels);
        if ((size != 4 && size != 6) || !orbit_minimum(labels))
            continue;
        auto first = component_types(labels, four_ports);
        auto second = component_types(all_labels ^ labels, four_ports);
        for (const auto& a : first) {
            for (const auto& b : second) {
                auto selected = a;
                selected.insert(selected.end(), b.begin(), b.end());
                if (!(has_reservation(candidates, selected.data(), 6) || repaired_six(candidates, selected))) {
                    std::cerr << "No matching certificate for disconnected profiles";
                    for (Mask p : selected)
                        std::cerr << ' ' << p;
                    std::cerr << '\n';
                    return false;
                }
                ++(size == 4 ? cases_two : cases_three);
            }
        }
    }
    std::cout << cases_two << " profiles with a two-core side, " << cases_three
              << " profiles with two three-core sides\n";
    return true;
}

bool check_dense_six(const std::vector<Forbidden>& candidates,
                     const std::vector<Mask>& three_ports,
                     const std::vector<Mask>& four_or_more, bool one_three) {
    std::vector<Mask> types;
    std::array<bool, all_labels + 1> legal{};
    for (Mask profile : four_or_more) {
        if (count(profile) <= (one_three ? 5 : 4)) {
            types.push_back(profile);
            legal[profile] = true;
        }
    }

    std::array<Mask, 6> chosen{};
    std::uint64_t profiles = 0;
    for (Mask root : one_three ? three_ports : types) {
        if (!orbit_minimum(root))
            continue;
        chosen[0] = root;
        std::vector<Mask> permitted;
        for (Mask profile : types)
            if (one_three || orbit_floor(profile) >= root)
                permitted.push_back(profile);

        auto finish = [&](Mask once, Mask twice, unsigned larger) {
            Mask shared = all_labels & ~once;
            Mask singles = once & ~twice;
            // With one three-port core and no five-port core, one
            // marked port belongs to a light core outside these six.
            Mask external = one_three && !larger ? all_labels & ~twice : 0;
            for (Mask seats = external;; seats &= seats - 1) {
                Mask seat = first_port(seats);
                Mask repeated = shared & ~seat;
                Mask available = (singles & ~seat) | (shared & seat);
                for (Mask subset = available;; subset = (subset - 1) & available) {
                    Mask first = repeated | subset;
                    Mask second = repeated | (available ^ subset);
                    if (first >= chosen[3] && second >= first && legal[first] && legal[second]
                            && larger + (count(first) == 5) + (count(second) == 5) <= 1) {
                        chosen[4] = first;
                        chosen[5] = second;
                        ++profiles;
                        if (!has_reservation(candidates, chosen.data(), 6)
                                && !repaired_six(candidates, {chosen.begin(), chosen.end()})) {
                            std::cerr << "No matching certificate for dense profiles";
                            for (Mask profile : chosen)
                                std::cerr << ' ' << profile;
                            std::cerr << '\n';
                            return false;
                        }
                    }
                    if (!subset)
                        break;
                }
                if (!seats)
                    break;
            }
            return true;
        };

        // Choose a sorted prefix; once four profiles are fixed, solve
        // the two final profiles from the exact remaining label counts.
        auto visit = [&](auto&& recurse, unsigned depth, std::size_t start,
                         Mask once, Mask twice, unsigned larger) -> bool {
            if (depth == 4)
                return finish(once, twice, larger);
            for (std::size_t i = start; i < permitted.size(); ++i) {
                Mask profile = permitted[i];
                unsigned next_larger = larger + (count(profile) == 5);
                if ((profile & twice) || next_larger > 1)
                    continue;
                chosen[depth] = profile;
                if (!recurse(recurse, depth + 1, i, once | profile,
                             twice | (once & profile), next_larger))
                    return false;
            }
            return true;
        };
        if (!visit(visit, 1, 0, root, 0, 0))
            return false;
    }
    std::cout << profiles << " dense six-core profiles with " << one_three << " three-port cores\n";
    return true;
}

int main(int argc, char** argv) {
    bool disconnected = argc == 2 && std::string_view(argv[1]) == "--disconnected";
    bool dense = argc == 2 && std::string_view(argv[1]) == "--dense";
    if (argc != 1 && !disconnected && !dense) {
        std::cerr << "usage: check-two-clique-heavy-cores [--disconnected | --dense]\n";
        return 2;
    }
    std::vector<Forbidden> candidates;
    for (unsigned a = 0; a < 4; ++a)
        for (unsigned b = 4; b < 8; ++b)
            for (unsigned c = a + 1; c < 4; ++c)
                for (unsigned d = 4; d < 8; ++d)
                    if (b != d)
                        candidates.push_back({forbidden(a, b), forbidden(c, d)});

    std::vector<Mask> heavy, three_ports, four_or_more;
    for (Mask profile = 1; profile < (Mask{1} << 12); ++profile) {
        if (count(profile) < 3 || count(profile & 15) > 2
                || count((profile >> 4) & 15) > 2 || count(profile >> 8) > 2)
            continue;
        heavy.push_back(profile);
        if (count(profile) >= 4)
            four_or_more.push_back(profile);
        else
            three_ports.push_back(profile);
    }

    if (disconnected) {
        std::vector<Mask> four_ports;
        for (Mask profile : four_or_more)
            if (count(profile) == 4)
                four_ports.push_back(profile);
        return check_disconnected(candidates, four_ports) ? 0 : 1;
    }

    if (dense) {
        return check_dense_six(candidates, three_ports, four_or_more, false)
            && check_dense_six(candidates, three_ports, four_or_more, true) ? 0 : 1;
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
    for (std::size_t i = 0; i < four_or_more.size(); ++i) {
        if (!orbit_minimum(four_or_more[i]))
            continue;
        for (std::size_t j = i; j < four_or_more.size(); ++j) {
            Mask a = four_or_more[i], b = four_or_more[j];
            for (std::size_t k = j; k < four_or_more.size(); ++k) {
                Mask c = four_or_more[k];
                if (a & b & c)
                    continue;
                Mask saturated = (a & b) | (a & c) | (b & c);
                for (std::size_t l = k; l < four_or_more.size(); ++l) {
                    Mask d = four_or_more[l];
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
              << triples << " triples, " << quadruples << " symmetry-reduced quadruples\n";
    for (unsigned larger = 0; larger <= 2; ++larger)
        if (!check_five(candidates, three_ports, four_or_more, larger))
            return 1;
    for (unsigned larger = 0; larger <= 3; ++larger)
        if (!check_six(candidates, three_ports, four_or_more, larger))
            return 1;
}
