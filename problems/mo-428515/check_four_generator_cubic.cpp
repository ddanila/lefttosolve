// Verify a finite cubic action in the truncated displacement algebra.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

namespace {
#ifdef CHECK_TRIPLE_PRODUCT
constexpr int letters = 6;
constexpr int max_degree = 6;
#else
constexpr int letters = 4;
constexpr int max_degree = 8;
#endif
constexpr int support_count = 1 << letters;

using Row = std::vector<std::uint64_t>;
using Polynomial = std::vector<int>;

void toggle(Row& row, int index) {
    row[index / 64] ^= std::uint64_t{1} << (index % 64);
}

template <class Function>
void for_each_bit(const Row& row, Function visit) {
    for (int block = 0; block < static_cast<int>(row.size()); ++block) {
        for (auto bits = row[block]; bits; bits &= bits - 1) {
            visit(64 * block + std::countr_zero(bits));
        }
    }
}

using Pivots = std::vector<Row>;

// Nonzero rows with an occupied pivot are replaced in place. The visitor
// decides whether a free column becomes a new pivot or part of a remainder.
template <class Function>
void eliminate(Row& row, const Pivots& pivots, Function free_column) {
    for (int block = 0; block < static_cast<int>(row.size()); ++block) {
        while (row[block]) {
            int index = 64 * block + std::countr_zero(row[block]);
            const Row& pivot = pivots[index];
            if (pivot.empty()) {
                if (free_column(index)) {
                    return;
                }
                toggle(row, index);
            } else {
                for (int j = block; j < static_cast<int>(row.size()); ++j) {
                    row[j] ^= pivot[j];
                }
            }
        }
    }
}

class CubicQuotient {
public:
    CubicQuotient() {
        powers[0] = 1;
        for (int degree = 1; degree <= max_degree; ++degree) {
            powers[degree] = letters * powers[degree - 1];
            offsets[degree] = offsets[degree - 1] + powers[degree - 1];
        }
        for (int degree = 0; degree <= max_degree; ++degree) {
            for (int word = 0; word < powers[degree]; ++word) {
                int support = 0;
                for (int i = 0, code = word; i < degree; ++i, code /= letters) {
                    support |= 1 << (code % letters);
                }
                local_indices.push_back(words_by_support[support].size());
                words_by_support[support].push_back(degrees.size());
                degrees.push_back(degree);
                supports.push_back(support);
                for (int letter = 0; letter < letters; ++letter) {
                    append[letter].push_back(
                        degree == max_degree ? -1 : offsets[degree + 1] + letters * word + letter);
                    prepend[letter].push_back(
                        degree == max_degree ? -1 : offsets[degree + 1] + letter * powers[degree] + word);
                }
            }
        }
        for (int support = 0; support < support_count; ++support) {
            relations[support].resize(words_by_support[support].size());
        }
    }

    void add_norms(int length) {
        for (int code = 0; code < powers[length]; ++code) {
            std::vector<int> word(length);
            for (int i = length - 1, remaining = code; i >= 0; --i, remaining /= letters) {
                word[i] = remaining % letters;
            }
            if (is_rotation_representative(word, code)) {
                add_norm(word);
            }
        }
        close_ideal();
    }

    bool report() const {
        auto dimensions = powers;
        for (auto [support, index] : ideal_basis) {
            --dimensions[degrees[words_by_support[support][index]]];
        }
        std::cout << "Graded dimensions:";
        for (int dimension : dimensions) {
            std::cout << ' ' << dimension;
        }
        std::cout << '\n';

        if constexpr (letters == 6) {
            return std::ranges::equal(dimensions, std::array{1, 6, 36, 175, 650, 1695, 3241}) &&
                   report_triple_product();
        }

        std::vector<Polynomial> first;
        std::vector<std::string> first_names;
        for (int a = 0; a < letters; ++a) {
            for (int b = a + 1; b < letters; ++b) {
                first.push_back(bracket({a}, {b}, 1));
                first_names.push_back("[" + std::to_string(a + 1) + "," + std::to_string(b + 1) + "]");
            }
        }
        std::vector<Polynomial> second;
        std::vector<std::string> second_names;
        for (std::size_t a = 0; a < first.size(); ++a) {
            for (std::size_t b = a + 1; b < first.size(); ++b) {
                second.push_back(bracket(first[a], first[b], 2));
                second_names.push_back("[" + first_names[a] + "," + first_names[b] + "]");
            }
        }

        Pivots image(powers[max_degree]);
        int rank = 0;
        for (std::size_t a = 0; a < second.size(); ++a) {
            for (std::size_t b = a + 1; b < second.size(); ++b) {
                Row remainder = reduce_top_degree(bracket(second[a], second[b], 4));
                eliminate(remainder, image, [&](int index) {
                    if (rank == 0) {
                        std::cout << "Surviving commutator: [" << second_names[a] << ','
                                  << second_names[b] << "]\n";
                    }
                    image[index] = std::move(remainder);
                    ++rank;
                    return true;
                });
            }
        }
        std::cout << "Third derived image rank: " << rank << '\n';
        return std::ranges::equal(dimensions, std::array{1, 4, 16, 50, 114, 181, 201, 165, 116}) &&
               rank == 14;
    }

private:
    bool report_triple_product() const {
        Polynomial terms;
        for (int a : bracket({0}, {1}, 1)) {
            for (int b : bracket({2}, {3}, 1)) {
                for (int c : bracket({4}, {5}, 1)) {
                    terms.push_back((a * powers[2] + b) * powers[2] + c);
                }
            }
        }
        Row remainder = reduce_top_degree(terms);
        bool survives = std::any_of(remainder.begin(), remainder.end(),
                                    [](std::uint64_t block) { return block != 0; });
        std::cout << "Triple commutator product survives: " << survives << '\n';
        return survives;
    }

    std::array<int, max_degree + 1> powers{};
    std::array<int, max_degree + 1> offsets{};
    std::vector<int> degrees, supports, local_indices;
    std::array<std::vector<int>, support_count> words_by_support;
    std::array<std::vector<int>, letters> append, prepend;
    std::array<Pivots, support_count> relations;
    std::vector<std::pair<int, int>> ideal_basis;
    std::size_t closed_rows = 0;

    static bool is_rotation_representative(const std::vector<int>& word, int code) {
        int length = word.size();
        for (int shift = 1; shift < length; ++shift) {
            int rotated = 0;
            for (int i = 0; i < length; ++i) {
                rotated = letters * rotated + word[(i + shift) % length];
            }
            if (rotated < code) {
                return false;
            }
        }
        return true;
    }

    void insert(Row row, int support) {
        eliminate(row, relations[support], [&](int index) {
            relations[support][index] = std::move(row);
            ideal_basis.emplace_back(support, index);
            return true;
        });
    }

    Row right_multiply_word(Row row, const std::vector<int>& word) const {
        for (int letter : word) {
            Row displacement(row.size());
            for_each_bit(row, [&](int index) {
                int target = append[letter][index];
                if (target >= 0) {
                    toggle(displacement, target);
                }
            });
            for (std::size_t i = 0; i < row.size(); ++i) {
                row[i] ^= displacement[i];
            }
        }
        return row;
    }

    void add_norm(const std::vector<int>& word) {
        Row unit((degrees.size() + 63) / 64);
        unit[0] = 1;
        Row norm = right_multiply_word(unit, word);
        Row square = right_multiply_word(norm, word);
        Row cube = right_multiply_word(square, word);
        for (std::size_t i = 0; i < norm.size(); ++i) {
            norm[i] ^= unit[i] ^ square[i] ^ cube[i];
        }

        // Setting generators to the identity isolates each exact support.
        std::array<Row, support_count> components;
        for_each_bit(norm, [&](int index) { toggle_component(components, index); });
        for (int support = 0; support < support_count; ++support) {
            if (!components[support].empty()) {
                insert(std::move(components[support]), support);
            }
        }
    }

    void toggle_component(std::array<Row, support_count>& components, int index) const {
        int support = supports[index];
        Row& component = components[support];
        if (component.empty()) {
            component.resize((words_by_support[support].size() + 63) / 64);
        }
        toggle(component, local_indices[index]);
    }

    void close_ideal() {
        while (closed_rows < ideal_basis.size()) {
            auto [support, index] = ideal_basis[closed_rows++];
            if (degrees[words_by_support[support][index]] == max_degree) {
                continue;
            }
            for (const auto* side : {&append, &prepend}) {
                for (int letter = 0; letter < letters; ++letter) {
                    int target_support = support | (1 << letter);
                    Row product((words_by_support[target_support].size() + 63) / 64);
                    for_each_bit(relations[support][index], [&](int i) {
                        int target = (*side)[letter][words_by_support[support][i]];
                        if (target >= 0) {
                            toggle(product, local_indices[target]);
                        }
                    });
                    insert(std::move(product), target_support);
                }
            }
        }
    }

    Polynomial bracket(const Polynomial& left, const Polynomial& right, int degree) const {
        Polynomial terms;
        for (int a : left) {
            for (int b : right) {
                terms.push_back(a * powers[degree] + b);
                terms.push_back(b * powers[degree] + a);
            }
        }
        return terms;
    }

    Row reduce_top_degree(const Polynomial& terms) const {
        std::array<Row, support_count> components;
        for (int word : terms) {
            toggle_component(components, offsets[max_degree] + word);
        }
        Row remainder((powers[max_degree] + 63) / 64);
        for (int support = 0; support < support_count; ++support) {
            eliminate(components[support], relations[support], [&](int index) {
                toggle(remainder, words_by_support[support][index] - offsets[max_degree]);
                return false;
            });
        }
        return remainder;
    }
};
}  // namespace

int main() {
    CubicQuotient quotient;
    for (int length = 1; length <= max_degree; ++length) {
        quotient.add_norms(length);
        std::cout << "Checked word length " << length << std::endl;
    }
    return quotient.report() ? 0 : 1;
}
