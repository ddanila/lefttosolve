"""Close reciprocal Pythagorean paths with an unrestricted fourth edge."""

from collections import defaultdict
from fractions import Fraction
from sys import stdin

from anchors import square


def rational_square(x):
    return square(x.numerator) and square(x.denominator)


def edge(x, y):
    return all(rational_square(t) and rational_square(t+1) for t in (x*y, x/y))


def grid(y, z, a, b, c, d):
    rows = [0, 1, 1/z**2, a/z, b/z]
    cols = [0, y/z, 1/(y*z), c/z, d/z]
    assert len(set(rows)) == len(set(cols)) == 5
    assert all(rational_square(a+b) for a in rows for b in cols)
    return rows, cols


def search(lines):
    graph = defaultdict(set)
    for line in lines:
        a, b, c, d = map(int, line.split())
        p, q = sorted((Fraction(a, b), Fraction(c, d)))
        x, y = p*q, q/p
        assert x > y > 1 and edge(x, y)
        graph[x].add(y)
        graph[y].add(x)
    # A reciprocal pair collapses at 1. This can supply one extra label,
    # never both, so a valid center already has two nontrivial neighbours.
    unit = Fraction(1)
    for x, neighbours in graph.items():
        if len(neighbours) >= 2 and edge(x, unit):
            neighbours.add(unit)
    paths = near = pairs = 0
    for y, neighbours in graph.items():
        for z in neighbours:
            if z <= y or len(neighbours) < 2 or len(graph[z]) < 2:
                continue
            hits = defaultdict(set)
            for x in neighbours - {z}:
                for w in graph[z] - {y}:
                    paths += 1
                    product = rational_square(x*w+1)
                    ratio = rational_square(x/w+1)
                    near += product or ratio
                    if product:
                        hits[x].add(1/w)
                        hits[1/x].add(w)
                    if ratio:
                        hits[x].add(w)
                        hits[1/x].add(1/w)
            seen = {}
            for a, good in hits.items():
                for c in good:
                    for d in good:
                        if c < d:
                            pairs += 1
                            if (c, d) in seen:
                                print(grid(y, z, a, seen[c, d], c, d))
                                return
                            seen[c, d] = a
    print(sum(unit in n for n in graph.values()), "unit extensions")
    print(len(graph), 'vertices,', paths, 'paths,', near, 'hits,', pairs, 'column pairs')


if __name__ == '__main__':
    search(stdin)
