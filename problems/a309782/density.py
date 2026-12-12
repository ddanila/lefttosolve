"""One-based cross-check of the pruning table and prefix-density calculation."""

from fractions import Fraction
from itertools import combinations


def first(a):
    return int(str(a)[0])


def extensions(support):
    # A row (a,d) contains the symbols which could follow a emitting d.
    rows = {(a, d): {b for b in support if 0 <= b-first(a) <= 9
                     and first(b)+d in support}
            for a in support for d in range(10)}
    while all(rows.values()):
        old = {key: values.copy() for key, values in rows.items()}
        for (a, d), values in old.items():
            following = rows[a, (d+1) % 10]
            if values == {a}:
                following.intersection_update({first(a)+d})
            if first(a)+d not in old[a, (d+1) % 10]:
                rows[a, d].discard(a)
        if rows == old:
            return rows
    return None


def candidates():
    # Missing 1 forces 9 and 3. Missing j >= 2 forces j+1.
    for support in combinations(range(3, 19), 12):
        s = set(support)
        if 9 not in s or len(s.intersection(range(3, 10))) < 6:
            continue
        if all(j in s or j+1 in s for j in range(2, 9)):
            yield support


def worst(singles, high):
    # Units of B/10 for X between B and 10B. Put the high prefixes
    # as late as possible when the one-digit prefix 1 is missing.
    covered = {i for i in range(10, 100) if i//10 in singles}
    covered.update(range(19-high, 19))
    count = Fraction(len(covered), 9)
    result = count/10
    for i in range(10, 100):
        count += int(i in covered)
        result = min(result, count/(i+1))
    return result


def lower_bound(minimum):
    values = []
    for r in range(6, 10):
        for singles in combinations(range(1, 10), r):
            if 1 not in singles and 3 not in singles:
                continue
            if any(j not in singles and j+1 not in singles for j in range(2, 9)):
                continue
            size = minimum if 1 not in singles and 2 not in singles else 12
            values.append(worst(singles, size-r))
    return min(values)


if __name__ == "__main__":
    supports = list(candidates())
    possible = [s for s in supports if extensions(s)]
    print("Size 12 before and after propagation:", len(supports), len(possible))
    if (len(supports), len(possible)) != (546, 245):
        raise ValueError("Counts differ from orbits.cpp")
    for size, expected in [(12, Fraction(4, 9)), (13, Fraction(13, 27)),
                           (14, Fraction(23, 45))]:
        bound = lower_bound(size)
        if bound != expected:
            raise ValueError((size, bound, expected))
        print("Conditional on minimum size when 1 and 2 are missing:",
              size, bound)
