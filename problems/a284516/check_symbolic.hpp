#pragma once
#include <array>
#include <fstream>
#include <map>

struct Diagram {
    // Node identifiers are local to a layer. Zero denotes the empty set.
    using Id = std::uint32_t;
    using Row = std::array<Id, 21>;
    std::array<std::map<Row, Id>, 10> unique;
    std::array<std::vector<Row>, 10> table;
    std::array<std::unordered_map<State, Id>, 10> pairs;

    Id intern(int d, const Row &row) {
        if (row == Row{}) return 0;
        auto [i, fresh] = unique[d].emplace(row, table[d].size() + 1);
        if (fresh) table[d].push_back(row);
        return i->second;
    }

    Id child(int d, Id id, int x) const {
        return id ? table[d][id - 1][x] : 0;
    }

    enum Op { unite, intersect, subtract };

    Id combine(int d, Id a, Id b, Op op) {
        if (op == unite) {
            if (!a) return b;
            if (!b || a == b) return a;
        } else if (op == intersect) {
            if (!a || !b) return 0;
            if (a == b) return a;
        } else {
            if (!a || a == b) return 0;
            if (!b) return a;
        }
        State key = (State(a) << 32) | b;
        auto &memo = pairs[d];
        auto i = memo.find(key);
        if (i != memo.end()) return i->second;
        Row row{};
        for (int x = 0; x <= 2*(d+1); ++x)
            row[x] = combine(d - 1, child(d,a,x), child(d,b,x), op);
        Id id = intern(d,row);
        memo.emplace(key,id);
        return id;
    }

    Id apply(Id a, Id b, Op op) {
        for (auto &memo : pairs) memo.clear();
        return combine(9,a,b,op);
    }

    // Preimage under one chosen digit. Each field transforms independently.
    Id pull(int d, Id id, int chosen, std::array<std::unordered_map<Id,Id>,10> &memo) {
        if (!id || d < 0) return id;
        auto i = memo[d].find(id);
        if (i != memo[d].end()) return i->second;
        Row row{};
        const int radius = d + 1;
        for (int x = 0;x <= 2 * radius;++x) {
            int age=x > radius ? x - radius : x;
            bool pending=x > radius;
            int y;
            if (d == chosen) {
                if (age && age != radius) continue;
                y=age ? 1 : radius + 1;
            } else {
                if (age == radius && pending) continue;
                y=(age > 0 && age < radius) ? x + 1 : 0;
            }
            row[x]=pull(d-1,child(d,id,y),chosen,memo);
        }
        Id result=intern(d,row);
        memo[d].emplace(id,result);
        return result;
    }

    Id pre(Id set) {
        Id result=0;
        for (int chosen = 0; chosen < 10;++chosen) {
            std::array<std::unordered_map<Id,Id>,10> memo;
            result = apply(result, pull(9, set, chosen, memo), unite);
        }
        return result;
    }

    template<class Iterator> Id build(int d, Iterator a, Iterator b) {
        if (a == b) return 0;
        if (d<0) return 1;
        Row row{};
        for (int x = 0; x <= 2 * (d + 1) && a != b;++x) {
            auto mid=std::partition_point(a,b,[&](State s){return int((s>>(5*d))&31)<=x;});
            row[x]=build(d-1,a,mid);
            a=mid;
        }
        return intern(d,row);
    }

    std::size_t nodes() const {
        std::size_t n = 0;
        for (const auto &layer : table) n += layer.size();
        return n;
    }
};

State diagram_fields(State state) {
    State grouped = 0;
    for (int digit = 0; digit < count; ++digit) {
        State field = (state >> (4 * digit)) & 15;
        if ((state >> (shift_mask + digit)) & 1) field += digit + 1;
        grouped |= field << (5 * digit);
    }
    return grouped;
}

Diagram::Id reachable_diagram(Diagram &diagram, const std::vector<State> &states) {
    std::vector<State> grouped_states;
    grouped_states.reserve(states.size());
    for (auto state : states) grouped_states.push_back(diagram_fields(state));
    std::sort(grouped_states.begin(), grouped_states.end());
    return diagram.build(9, grouped_states.begin(), grouped_states.end());
}

bool check_symbolic(Diagram &diagram, Diagram::Id reachable) {
    std::printf("reachable nodes %zu\n", diagram.nodes());

    Diagram::Id universe = 1;
    for (int digit = 0; digit < 10; ++digit) {
        Diagram::Row row{};
        for (int field = 0; field <= 2 * (digit + 1); ++field) row[field] = universe;
        universe = diagram.intern(digit, row);
    }

    const State zero = 1;
    auto reset = diagram.build(9, &zero, &zero + 1);
    if (diagram.apply(reset, reachable, Diagram::subtract)) return false;
    const auto outside = diagram.apply(universe, reachable, Diagram::subtract);
    if (diagram.apply(reachable, diagram.pre(outside), Diagram::intersect)) return false;
    std::printf("symbolic closure verified, total nodes %zu\n", diagram.nodes());

    auto live = reachable;
    for (int length = 1; length <= 25; ++length) {
        if (length <= 10)
            live = diagram.apply(reachable, diagram.pre(live), Diagram::intersect);
        const auto one_step_closer =
            diagram.apply(reachable, diagram.pre(reset), Diagram::intersect);
        reset = diagram.apply(reset, one_step_closer, Diagram::unite);
    }
    std::printf("total nodes after 25 rounds: %zu\n", diagram.nodes());
    return diagram.apply(live, reset, Diagram::subtract) == 0;
}


// The certificate stores each layer's row count and children, then the root.
// Every integer is an unsigned little-endian 16-bit word.
bool write_certificate(const char *path, const Diagram &diagram, Diagram::Id root) {
    for (const auto &layer : diagram.table)
        if (layer.size() > 65535) return false;

    std::ofstream out(path, std::ios::binary);
    auto write_word = [&](unsigned value) {
        const unsigned char bytes[] = {
            static_cast<unsigned char>(value),
            static_cast<unsigned char>(value >> 8)
        };
        out.write(reinterpret_cast<const char *>(bytes), sizeof(bytes));
    };
    for (int digit = 0; digit < 10; ++digit) {
        const auto &layer = diagram.table[digit];
        write_word(layer.size());
        for (const auto &row : layer)
            for (int field = 0; field <= 2 * (digit + 1); ++field)
                write_word(row[field]);
    }
    write_word(root);
    out.close();
    return bool(out);
}

bool read_certificate(const char *path, Diagram &diagram, Diagram::Id &root) {
    std::ifstream in(path, std::ios::binary);
    auto read_word = [&]() {
        const int low = in.get();
        const int high = in.get();
        return low < 0 || high < 0 ? -1 : low + 256 * high;
    };
    for (int digit = 0; digit < 10; ++digit) {
        const int rows = read_word();
        const int previous = digit ? diagram.table[digit - 1].size() : 1;
        if (rows < 0) return false;
        for (int index = 1; index <= rows; ++index) {
            Diagram::Row row{};
            for (int field = 0; field <= 2 * (digit + 1); ++field) {
                const int child = read_word();
                if (child < 0 || child > previous) return false;
                row[field] = child;
            }
            if (diagram.intern(digit, row) != static_cast<Diagram::Id>(index)) return false;
        }
    }
    const int id = read_word();
    if (id <= 0 || static_cast<std::size_t>(id) > diagram.table.back().size()
        || in.peek() != std::char_traits<char>::eof()) return false;
    root = id;
    return true;
}
