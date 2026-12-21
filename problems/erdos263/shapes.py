"""Classify primitive quadruples from Triples.cpp output, preserving every scale."""
from collections import Counter
from math import prod
import sys

from cycles import ancestors, certificate, extend, primitive, recurrent, square, verify


def audit_shapes(edges, limit):
    core, components = recurrent(edges)
    counts = Counter(primitive(tuple(x*x for x in e)) for e in extend(core, limit))
    kept, killed = {}, Counter()
    for word, count in counts.items():
        roots, dead = ancestors(word)
        if roots:
            kept[word] = count
            continue
        # The singletons are nonsquares by construction. For <= 3 classes
        # the only other possible odd relation is the full triple.
        if not 1 <= len(dead) <= 3 or (len(dead) == 3 and square(prod(dead))):
            raise ValueError(('unclassified', word, dead))
        p = certificate(word)
        if p is None or not verify(word, p):
            raise ValueError(('missing witness', word))
        killed[len(dead), sum(x < 0 for x in dead)] += 1
    return components, killed, kept


def overlaps(kept):
    # Include the constant shape as a possible neighbor in either direction.
    constant = (1, 1, 1, 1)
    words = set(kept) | {constant}
    return {(a, b) for a in words for b in words if a != constant or b != constant
            if primitive(a[1:]) == primitive(b[:-1])}


if __name__ == '__main__':
    data = [tuple(map(int, row.split())) for row in sys.stdin]
    components, killed, kept = audit_shapes(data, int(sys.argv[1]))
    print(components, sorted(killed.items()), sorted(kept.items()), overlaps(kept))
