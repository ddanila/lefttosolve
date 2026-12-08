#!/usr/bin/env python3
"""Check multilinear consequences of the cubic associative identity in characteristic two."""

from itertools import permutations, product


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


if __name__ == '__main__':
    main()
