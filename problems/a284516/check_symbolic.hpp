#pragma once
#include <array>
#include <fstream>
#include <map>

// A negative result means the chosen digit is illegal for this field.
inline int field_image(int layer, int field, int chosen) {
    const int radius = layer + 1;
    const bool pending = field > radius;
    const int age = pending ? field - radius : field;
    if (layer == chosen) {
        if (age == 0) return radius + 1;
        return age == radius ? 1 : -1;
    }
    if (age == radius && pending) return -1;
    return (age > 0 && age < radius) ? field + 1 : 0;
}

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

    enum Op { unite, subtract };

    Id combine(int d, Id a, Id b, Op op) {
        if (op == unite) {
            if (!a) return b;
            if (!b || a == b) return a;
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

    // Pull back one digit while restricting the source to the given domain.
    Id pull(int d, Id domain, Id target, int chosen) {
        if (!domain || !target) return 0;
        if (d < 0) return 1;
        const State key = (State(domain) << 32) | target;
        auto &memo = pairs[d];
        auto i = memo.find(key);
        if (i != memo.end()) return i->second;
        Row row{};
        const int radius = d + 1;
        for (int x = 0; x <= 2 * radius; ++x) {
            const Id source = child(d, domain, x);
            if (!source) continue;
            const int y = field_image(d, x, chosen);
            if (y < 0) continue;
            row[x] = pull(d - 1, source, child(d, target, y), chosen);
        }
        const Id result = intern(d, row);
        memo.emplace(key, result);
        return result;
    }

    Id pre(Id domain, Id target) {
        Id result = 0;
        for (int chosen = 0; chosen < count; ++chosen) {
            for (auto &memo : pairs) memo.clear();
            const auto part = pull(count - 1, domain, target, chosen);
            result = apply(result, part, unite);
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

    void compact(Id &domain, Id &live, Id &reset) {
        Diagram kept;
        std::array<std::vector<Id>, count> remap;
        for (int digit = 0; digit < count; ++digit)
            remap[digit].resize(table[digit].size() + 1);
        auto copy = [&](auto &&recurse, int digit, Id id) -> Id {
            if (!id || digit < 0) return id;
            Id &mapped = remap[digit][id];
            if (mapped) return mapped;
            Row row{};
            for (int field = 0; field <= 2 * (digit + 1); ++field)
                row[field] = recurse(recurse, digit - 1, child(digit, id, field));
            mapped = kept.intern(digit, row);
            return mapped;
        };
        domain = copy(copy, count - 1, domain);
        live = copy(copy, count - 1, live);
        reset = copy(copy, count - 1, reset);
        *this = std::move(kept);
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
    if (diagram.pre(reachable, outside)) return false;
    std::printf("symbolic closure verified, total nodes %zu\n", diagram.nodes());

    auto live = reachable;
    auto peak = diagram.nodes();
    diagram.compact(reachable, live, reset);
    for (int length = 1; length <= 25; ++length) {
        if (length <= 10)
            live = diagram.pre(reachable, live);
        const auto one_step_closer = diagram.pre(reachable, reset);
        reset = diagram.apply(reset, one_step_closer, Diagram::unite);
        peak = std::max(peak, diagram.nodes());
        diagram.compact(reachable, live, reset);
    }
    const bool included = diagram.apply(live, reset, Diagram::subtract) == 0;
    peak = std::max(peak, diagram.nodes());
    std::printf("nodes after 25 rounds and inclusion test: %zu, peak rows: %zu\n",
                diagram.nodes(), peak);
    return included;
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
