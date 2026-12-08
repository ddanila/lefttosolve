#!/usr/bin/env python3
"""Compute the arity-five colored quotient by extending the prefix and suffix ideals."""

import argparse
from dataclasses import dataclass
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial


def change_count(counts, index, change):
    return counts[:index] + (counts[index] + change,) + counts[index + 1:]


def words(counts):
    if not any(counts):
        yield ()
        return
    for i, count in enumerate(counts):
        if count:
            for suffix in words(change_count(counts, i, -1)):
                yield (i,) + suffix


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


@dataclass
class Quotient:
    basis: tuple
    columns: tuple
    offsets: tuple
    pivots: dict
    normal: tuple


def project(word, counts):
    if not word:
        return 1
    state = quotient(counts)
    color = word[0]
    suffix_coordinates = project(word[1:], change_count(counts, color, -1))
    value = 0
    for i in set_bits(suffix_coordinates):
        value ^= state.normal[state.offsets[color] + i]
    return value


@cache
def quotient(counts):
    n = sum(counts)
    if n == 0:
        return Quotient(((),), ((),), (), {}, (1,))

    smaller = {color: quotient(change_count(counts, color, -1))
               for color, count in enumerate(counts) if count}
    offsets = [0] * len(counts)
    columns = []
    for color, state in smaller.items():
        offsets[color] = len(columns)
        columns.extend((color,) + word for word in state.basis)

    def left_project(word):
        color = word[0]
        suffix = change_count(counts, color, -1)
        return project(word[1:], suffix) << offsets[color]

    pivots = {}

    def insert(row):
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                return
            row ^= pivots[pivot]

    # A previous relation with a left context still has a left context
    # after appending a letter. The left projection already kills it.
    for color, state in smaller.items():
        extended = [left_project(word + (color,)) for word in state.columns]
        for relation in state.pivots.values():
            row = 0
            for i in set_bits(relation):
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
    return Quotient(tuple(basis), tuple(columns), tuple(offsets), pivots, tuple(normal))


def screen_products(counts):
    pairs = tuple(combinations(range(len(counts)), 2))
    examined = 0
    survivors = 0

    @cache
    def transition(prefix, a, b):
        extended = change_count(change_count(prefix, a, 1), b, 1)
        return tuple(project(word + (a, b), extended) ^ project(word + (b, a), extended)
                     for word in quotient(prefix).basis)

    @cache
    def completions(remaining):
        if not any(remaining):
            return 1
        return sum(completions(change_count(change_count(remaining, a, -1), b, -1))
                   for a, b in pairs if remaining[a] and remaining[b])

    def visit(prefix, remaining, coordinates, chosen):
        nonlocal examined, survivors
        if not coordinates:
            examined += completions(remaining)
            return
        if not any(remaining):
            examined += 1
            if survivors == 0:
                print('First surviving pairs:', *chosen)
            survivors += 1
            return
        for a, b in pairs:
            if not (remaining[a] and remaining[b]):
                continue
            value = 0
            images = transition(prefix, a, b)
            for i in set_bits(coordinates):
                value ^= images[i]
            visit(change_count(change_count(prefix, a, 1), b, 1),
                  change_count(change_count(remaining, a, -1), b, -1),
                  value, chosen + ((a, b),))

    visit((0,) * len(counts), counts, 1, ())
    print(f'Surviving orders: {survivors} of {examined}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('counts', nargs='+', type=int, help='positive color multiplicities')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--emit', action='store_true', help='write coordinates for the C++ checker')
    mode.add_argument('--screen-products', action='store_true', help='test products in this quotient')
    options = parser.parse_args()
    counts = tuple(options.counts)
    if min(counts) <= 0:
        parser.error('multiplicities must be positive')
    if options.emit and (len(counts) != 4 or sum(counts) > 15):
        parser.error('coordinate export requires four colors and degree at most 15')
    if options.screen_products and sum(counts) % 2:
        parser.error('pair products require even degree')

    dimension = len(quotient(counts).basis)
    if options.emit:
        if dimension > 512:
            parser.error('coordinate export supports at most 512 free columns')
        print(*counts, dimension)
        mask = (1 << 64) - 1
        for word in words(counts):
            coordinates = project(word, counts)
            print(*(coordinates >> shift & mask for shift in range(0, dimension, 64)))
    else:
        columns = factorial(sum(counts))
        for count in counts:
            columns //= factorial(count)
        print(f'Counts {counts}, {columns} columns, arity-five dimension {dimension}.')
        if options.screen_products:
            screen_products(counts)


if __name__ == '__main__':
    main()
