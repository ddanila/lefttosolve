#!/usr/bin/env python3
"""Check truncated displacement-algebra bounds for three cubic generators."""

import argparse
from itertools import combinations, product


def check(degree):
    sizes = [3**length for length in range(degree + 1)]
    offsets = [sum(sizes[:length]) for length in range(degree + 1)]
    top = sum(sizes) - 1
    unit = 1 << top
    moves = []
    for on_left in (False, True):
        for letter in range(3):
            column = []
            for length in range(degree):
                for word in range(sizes[length]):
                    index = letter * sizes[length] + word if on_left else 3 * word + letter
                    column.append(1 << (top - offsets[length + 1] - index))
            moves.append(column)

    short_mask = -1 << sizes[degree]
    pivots = {}
    relations = []

    def multiply(vector, column):
        vector &= short_mask
        result = 0
        while vector:
            bit_index = vector.bit_length() - 1
            result ^= column[top - bit_index]
            vector ^= 1 << bit_index
        return result

    def right_multiply_word(vector, word):
        for letter in word:
            vector ^= multiply(vector, moves[letter])
        return vector

    def insert(vector):
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector
                relations.append(vector)
                return
            vector ^= pivots[pivot]

    for length in range(1, 6):
        for word in product(range(3), repeat=length):
            g = right_multiply_word(unit, word)
            square = right_multiply_word(g, word)
            cube = right_multiply_word(square, word)
            insert(unit ^ g ^ square ^ cube)

    # Insertion appends to this list, so this loop closes the entire span.
    for relation in relations:
        for column in moves:
            insert(multiply(relation, column))

    dimensions = []
    for offset, size in zip(offsets, sizes):
        rank = sum(top - index in pivots for index in range(offset, offset + size))
        dimensions.append(size - rank)

    def bracket(left, right):
        return [a + b for a in left for b in right] + [b + a for a in left for b in right]

    def word_sum(words):
        result = 0
        for word in words:
            index = 0
            for letter in word:
                index = 3 * index + letter
            result ^= 1 << (top - offsets[len(word)] - index)
        return result

    degree_eight_mask = -1 << sum(sizes[9:])

    def vanishes(vector):
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                return False
            vector ^= pivots[pivot] & degree_eight_mask
        return True

    first = [bracket([(a,)], [(b,)]) for a, b in combinations(range(3), 2)]
    second = [bracket(a, b) for a, b in combinations(first, 2)]
    third_vanishes = [vanishes(word_sum(bracket(a, b))) for a, b in combinations(second, 2)]
    return dimensions, third_vanishes


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--degree', type=int, choices=(8, 9), default=8)
    args = parser.parse_args()
    dimensions, third_vanishes = check(args.degree)
    print('Graded dimensions:', dimensions)
    print('Degree-eight third derived words vanish:', third_vanishes)
    assert dimensions[:9] == [1, 3, 9, 20, 31, 33, 24, 9, 3]
    assert all(third_vanishes)
    if args.degree == 9:
        assert dimensions[9] == 0
