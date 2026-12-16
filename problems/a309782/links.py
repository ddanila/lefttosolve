"""Measure bidirectional transition pruning for cycles missing 1 and 2."""

from itertools import combinations

from density import extensions, first


def trim(rows):
    # A linked pair witnesses a successor for its first row and a
    # predecessor for its second row. See DigitRows.link in LocalRows.lean.
    incoming = {key: set() for key in rows}
    outgoing = {key: set() for key in rows}
    for (a, d), followers in rows.items():
        for b in followers:
            c = first(b) + d
            for e in range(10):
                if c not in rows[b, e]:
                    continue
                if a == b and e != (d + 1) % 10:
                    continue
                if a != b and rows[b, (e - 1) % 10] <= {b}:
                    continue
                outgoing[a, d].add(b)
                incoming[b, e].add(c)
    return {key: incoming[key] & outgoing[key] for key in rows}


def measure(size):
    tested = changed = eliminated = removed = 0
    for support in combinations(range(3, 19), size):
        if not {3, 9} <= set(support) or sum(a <= 9 for a in support) < 6:
            continue
        rows = extensions(support)
        if not rows:
            continue
        tested += 1
        before = sum(map(len, rows.values()))
        while all(rows.values()):
            new = trim(rows)
            if new == rows:
                break
            rows = new
        delta = before - sum(map(len, rows.values()))
        removed += delta
        changed += delta > 0
        eliminated += not all(rows.values())
    return tested, changed, eliminated, removed


if __name__ == "__main__":
    for size in (12, 13):
        print(size, measure(size))
