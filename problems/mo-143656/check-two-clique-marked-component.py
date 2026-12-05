#!/usr/bin/env python3
"""Check the two-four-clique pattern with at least three fully marked cores."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations

TRIPLES = tuple(tuple(map(int, row)) for row in '000 011 101 110 222 233 323 332'.split())
LABELS_PER_LAYER = 4
FULL_CORES = 3


def forbidden(pair):
    return frozenset((layer, label) for vertex in pair
                     for layer, label in enumerate(TRIPLES[vertex]))


def covering_matchings(ports, excluded, avoid=()):
    def visit(core, used, chosen):
        if core == len(ports):
            yield chosen
            return
        for label in ports[core]:
            if (label not in excluded and label not in used
                    and (not avoid or label != avoid[core])):
                yield from visit(core + 1, used | {label}, chosen + (label,))

    return visit(0, set(), ())


def has_two_matchings(ports, choices):
    for first, second in choices:
        for left in covering_matchings(ports, first):
            if next(covering_matchings(ports, second, left), None) is not None:
                return True
    return False


def large_remaining_core(layers):
    # There are six unused marked ports. A fourth core that uses five
    # or six of them is the only one that might need to be reserved.
    remaining = []
    for layer, edges in enumerate(layers):
        counts = Counter(v for edge in edges for v in edge)
        remaining.extend((layer, v) for v in range(LABELS_PER_LAYER)
                         for _ in range(2 - counts[v]))
    for size in (5, 6):
        for profile in set(combinations(remaining, size)):
            if len(set(profile)) == size:
                yield profile


def main():
    independent = [(i, j) for i in range(4) for j in range(4, 8)]
    choices = [(forbidden(a), forbidden(b)) for a, b in combinations(independent, 2)
               if not set(a) & set(b)]
    edges = list(combinations(range(LABELS_PER_LAYER), 2))
    unordered = [layer for layer in combinations_with_replacement(edges, FULL_CORES)
                 if max(Counter(v for edge in layer for v in edge).values()) <= 2]
    ordered = sorted({order for layer in unordered for order in permutations(layer)})
    checked = Counter()
    # Core names are arbitrary, so order the first layer only.
    for first in unordered:
        for second in ordered:
            for third in ordered:
                layers = (first, second, third)
                ports = [tuple((layer, label) for layer, edge in enumerate(core) for label in edge)
                         for core in zip(*layers)]
                for extra in [(), *large_remaining_core(layers)]:
                    reserved = ports + ([extra] if extra else [])
                    if not has_two_matchings(reserved, choices):
                        raise ValueError(f'no covering matchings for {reserved}')
                    checked[len(reserved)] += 1
    print(f'{len(unordered)} unordered layers, {len(ordered)} ordered layers, {dict(checked)}')


if __name__ == '__main__':
    main()
