"""Enumerate Frobenius-type fusion-rule tables with dimensions in a finite range."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import isqrt
import argparse


def solve(equations, lower, upper):
    """Enumerate all integral solutions within the current coefficient intervals."""
    changed = True
    while changed:
        changed = False
        for terms, target in equations:
            minimum = sum(lower[index] * weight for index, weight in terms.items())
            maximum = sum(upper[index] * weight for index, weight in terms.items())
            if not minimum <= target <= maximum:
                return
            for index, weight in terms.items():
                lo = max(lower[index], upper[index] - (maximum - target) // weight)
                hi = min(upper[index], lower[index] + (target - minimum) // weight)
                if lo > hi:
                    return
                if lo != lower[index] or hi != upper[index]:
                    lower[index], upper[index] = lo, hi
                    changed = True
    undecided = [index for index in range(len(lower)) if lower[index] != upper[index]]
    if not undecided:
        yield lower
        return
    index = min(undecided, key=lambda index: upper[index] - lower[index])
    for value in range(lower[index], upper[index] + 1):
        next_lower, next_upper = lower.copy(), upper.copy()
        next_lower[index] = next_upper[index] = value
        yield from solve(equations, next_lower, next_upper)


def tables(dimensions, dual):
    """Yield the associative and simple flags for every tensor with these dimensions."""
    unit = len(dimensions)
    nonunits = range(unit)
    basis = range(unit + 1)
    triples = tuple(product(nonunits, repeat=3))

    def orbit(triple):
        i, j, k = triple
        reverse_dual = (dual[k], dual[j], dual[i])
        return min(word[offset:] + word[:offset]
                   for word in (triple, reverse_dual) for offset in range(3))

    keys = sorted({orbit(triple) for triple in triples})
    key_index = {key: index for index, key in enumerate(keys)}
    index_of = {triple: key_index[orbit(triple)] for triple in triples}
    equations = []
    for i, j in product(nonunits, repeat=2):
        terms = Counter()
        for k, dimension in enumerate(dimensions):
            terms[index_of[i, j, dual[k]]] += dimension
        equations.append((terms, dimensions[i] * dimensions[j] - (dual[i] == j)))
    bounds = []
    for i, j, k in keys:
        a, b, c = dimensions[i], dimensions[j], dimensions[k]
        bounds.append(min(a * b // c, a * c // b, b * c // a))

    for tensor in solve(equations, [0] * len(bounds), bounds):
        def coefficient(i, j, k):
            if i == unit:
                return int(j == k)
            if j == unit:
                return int(i == k)
            if k == unit:
                return int(i == dual[j])
            return tensor[index_of[i, j, dual[k]]]

        associative = all(
            sum(coefficient(i, j, h) * coefficient(h, k, goal) for h in basis)
            == sum(coefficient(j, k, h) * coefficient(i, h, goal) for h in basis)
            for i, j, k in triples for goal in basis)
        if not associative:
            yield False, False
            continue

        def generates(generator):
            seen = {unit}
            pending = [unit]
            while pending:
                j = pending.pop()
                for i in {generator, dual[generator]}:
                    for k in nonunits:
                        if k not in seen and coefficient(i, j, k):
                            seen.add(k)
                            pending.append(k)
            return len(seen) == len(basis)

        yield True, all(generates(generator) for generator in nonunits)


def simple_dimension_tuples(least_dimension, nonunits):
    """Use generation by a least-dimension element to bound each sorted dimension."""
    def extend(prefix):
        if len(prefix) == nonunits - 1:
            subtotal = 1 + sum(value * value for value in prefix)
            maximum = least_dimension ** nonunits
            for divisor in range(1, isqrt(subtotal) + 1):
                quotient, remainder = divmod(subtotal, divisor)
                if remainder:
                    continue
                for candidate in {divisor, quotient}:
                    if prefix[-1] <= candidate <= maximum:
                        yield (*prefix, candidate)
            return
        maximum = least_dimension ** (len(prefix) + 1)
        for dimension in range(prefix[-1], maximum + 1):
            yield from extend((*prefix, dimension))

    yield from extend((least_dimension,))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('maximum_dimension', type=int, nargs='?')
    parser.add_argument('--maximum-least-dimension', type=int)
    args = parser.parse_args()
    if (args.maximum_dimension is None) == (args.maximum_least_dimension is None):
        parser.error('specify either maximum_dimension or --maximum-least-dimension')
    for nonunits in range(2, 5):
        counts = dict(tuples=0, tensors=0, associative=0, simple=0)
        if args.maximum_dimension is not None:
            tuples = combinations_with_replacement(range(2, args.maximum_dimension + 1), nonunits)
        else:
            tuples = (dimensions for least in range(2, args.maximum_least_dimension + 1)
                      for dimensions in simple_dimension_tuples(least, nonunits))
        for dimensions in tuples:
            total = 1 + sum(value * value for value in dimensions)
            if any(total % value for value in dimensions):
                continue
            counts['tuples'] += 1
            for dual in permutations(range(nonunits)):
                if any(dual[dual[i]] != i or dimensions[dual[i]] != dimensions[i]
                       for i in range(nonunits)):
                    continue
                for associative, simple in tables(dimensions, dual):
                    counts['tensors'] += 1
                    counts['associative'] += associative
                    counts['simple'] += simple
                    if simple:
                        print(f'Simple table: dimensions={(1, *dimensions)} dual={dual} total={total}', flush=True)
        print(f'Rank {nonunits + 1}: {counts}', flush=True)


if __name__ == '__main__':
    main()
