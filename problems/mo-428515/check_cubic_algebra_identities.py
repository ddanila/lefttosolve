#!/usr/bin/env python3
"""Check multilinear consequences of the cubic associative identity in characteristic two."""

from functools import cache
from itertools import combinations, permutations, product
from math import comb


def polynomial_mask(words, columns):
    mask = 0
    for word in words:
        mask ^= 1 << columns[word]
    return mask


def reduce_row(row, pivots):
    while row:
        pivot = row.bit_length() - 1
        if pivot not in pivots:
            break
        row ^= pivots[pivot]
    return row


def multilinear_relations(degree):
    columns = {word: i for i, word in enumerate(permutations(range(degree)))}
    pivots = {}
    for word in columns:
        for start in range(degree - 2):
            for cut1 in range(start + 1, degree - 1):
                for cut2 in range(cut1 + 1, degree):
                    for end in range(cut2 + 1, degree + 1):
                        blocks = word[start:cut1], word[cut1:cut2], word[cut2:end]
                        if blocks != tuple(sorted(blocks)):
                            continue
                        row = polynomial_mask(
                            (word[:start] + a + b + c + word[end:]
                             for a, b, c in permutations(blocks)),
                            columns,
                        )
                        row = reduce_row(row, pivots)
                        if row:
                            pivots[row.bit_length() - 1] = row
    return columns, pivots


def commutator(left, right):
    return [word for a, b in product(left, right) for word in (a + b, b + a)]


@cache
def lie_words(word):
    if len(word) == 1:
        return (word,)
    expanded = commutator(lie_words(word[:-1]), (word[-1:],))
    parity = set()
    for term in expanded:
        parity.symmetric_difference_update((term,))
    return tuple(sorted(parity))


def polarized_orders(arity):
    for order in permutations(range(arity)):
        descents = sum(a > b for a, b in zip(order, order[1:]))
        if descents <= 2 and comb(arity - 1 - descents, 2 - descents) % 2:
            yield order


def group_displacement_relations(degree, *, single_letters=False):
    columns = {word: i for i, word in enumerate(permutations(range(degree)))}
    pivots = {}
    for arity in range(3, degree + 1):
        orders = tuple(polarized_orders(arity))
        for cuts in combinations(range(degree + 1), arity + 1):
            start, end = cuts[0], cuts[-1]
            if single_letters and end - start != arity:
                continue
            for word in columns:
                blocks = tuple(word[a:b] for a, b in zip(cuts, cuts[1:]))
                if single_letters:
                    labels = word[start:end]
                    if labels[0] != min(labels) or labels[1] > labels[-1]:
                        continue
                if any(block[0] != min(block) for block in blocks):
                    continue
                expansions = tuple(map(lie_words, blocks))
                row = polynomial_mask(
                    (word[:start] + sum(terms, ()) + word[end:]
                     for order in orders
                     for terms in product(*(expansions[i] for i in order))),
                    columns,
                )
                row = reduce_row(row, pivots)
                if row:
                    pivots[row.bit_length() - 1] = row
    return columns, pivots


def main():
    first = [commutator([(i,)], [(i + 1,)]) for i in (0, 2, 4)]
    degree4, rows4 = multilinear_relations(4)
    degree6, rows6 = multilinear_relations(6)
    second_derived = polynomial_mask(commutator(*first[:2]), degree4)
    triple_product = polynomial_mask(
        (a + b + c for a, b, c in product(*first)), degree6,
    )
    if not reduce_row(second_derived, rows4):
        raise SystemExit('The second derived bracket unexpectedly vanished.')
    if reduce_row(triple_product, rows6):
        raise SystemExit('The triple commutator product did not reduce to zero.')
    print('Second derived bracket survives in degree four.')
    print('The product of three commutators vanishes in degree six.')

    group_columns, group_rows = group_displacement_relations(6)
    if group_columns != degree6 or not reduce_row(triple_product, group_rows):
        raise SystemExit('The triple product unexpectedly vanished under the group relations.')
    _, letter_rows = group_displacement_relations(6, single_letters=True)
    if len(letter_rows) != len(group_rows):
        raise SystemExit('Lie block substitutions increased the degree-six relation rank.')
    print(f'Dihedral single-letter representatives leave dimension {len(group_columns) - len(letter_rows)} in degree six.')
    print('The triple product survives those group relations.')


if __name__ == '__main__':
    main()
