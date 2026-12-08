#!/usr/bin/env python3
"""Compute the arity-five colored quotient by extending the prefix and suffix ideals."""

import argparse
from functools import cache
from itertools import permutations
from math import comb


def remove(counts, index):
    return counts[:index] + (counts[index] - 1,) + counts[index + 1:]


@cache
def words(counts):
    if not any(counts):
        return ((),)
    return tuple(
        (i,) + suffix
        for i, count in enumerate(counts) if count
        for suffix in words(remove(counts, i))
    )


@cache
def polarization_orders(n):
    rows = []
    for order in permutations(range(n)):
        descents = sum(a > b for a, b in zip(order, order[1:]))
        if descents <= 2 and comb(n - 1 - descents, 2 - descents) % 2:
            rows.append(order)
    return rows


def set_bits(value):
    while value:
        lowest = value & -value
        yield lowest.bit_length() - 1
        value ^= lowest


@cache
def quotient(counts):
    n = sum(counts)
    if n == 0:
        return ((),), {(): 1}
    smaller = {c: quotient(remove(counts, c)) for c, m in enumerate(counts) if m}
    offsets = {}
    columns = []
    for c, (basis, _) in smaller.items():
        offsets[c] = len(columns)
        columns.extend((c,) + word for word in basis)

    def left_project(word):
        return smaller[word[0]][1][word[1:]] << offsets[word[0]]

    pivots = {}

    def insert(row):
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                return
            row ^= pivots[pivot]

    # Generate the remaining relations by appending one letter to each prefix kernel.
    for c, (basis, projections) in smaller.items():
        basis_set = set(basis)
        extended = [left_project(w + (c,)) for w in basis]
        for word, projection in projections.items():
            if word in basis_set:
                continue
            row = left_project(word + (c,))
            for i in set_bits(projection):
                row ^= extended[i]
            insert(row)
    if 3 <= n <= 5:
        for word in words(counts):
            row = 0
            for order in polarization_orders(n):
                row ^= left_project(tuple(word[i] for i in order))
            insert(row)
    basis = []
    normal = []
    for column, word in enumerate(columns):
        if column in pivots:
            value = 0
            for i in set_bits(pivots[column] ^ (1 << column)):
                value ^= normal[i]
        else:
            value = 1 << len(basis)
            basis.append(word)
        normal.append(value)
    projections = {}
    for word in words(counts):
        value = 0
        for i in set_bits(left_project(word)):
            value ^= normal[i]
        projections[word] = value
    return tuple(basis), projections


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('counts', nargs=4, type=int, help='four positive color multiplicities')
    parser.add_argument('--emit', action='store_true', help='write coordinates for the C++ checker')
    options = parser.parse_args()
    counts = tuple(options.counts)
    if min(counts) <= 0 or sum(counts) > 15:
        parser.error('multiplicities must be positive and sum to at most 15')
    basis, projections = quotient(counts)
    dimension = len(basis)
    if options.emit:
        if dimension > 512:
            parser.error('coordinate export supports at most 512 free columns')
        print(*counts, dimension)
        mask = (1 << 64) - 1
        for word in words(counts):
            coordinates = projections[word]
            print(*(coordinates >> shift & mask for shift in range(0, dimension, 64)))
    else:
        print(f'Counts {counts}, {len(projections)} columns, arity-five dimension {dimension}.')


if __name__ == '__main__':
    main()
