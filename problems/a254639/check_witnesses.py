"""Generate witnesses for the finite A254639.R1.H1 obligation."""

from itertools import count, takewhile


def values_through(form, limit):
    return list(takewhile(lambda value: value <= limit, map(form, count())))


def witnesses(limit, required):
    triangular = values_through(lambda x: x * (x + 1) // 2, limit)
    positive = values_through(lambda y: y * (3 * y + 2), limit)
    negative = values_through(lambda z: z * (3 * z - 2), limit)

    # Count by value with multiplicity, once for each pair of indices.
    pairs = [0] * (limit + 1)
    for y in positive:
        for z in negative:
            if y + z > limit:
                break
            pairs[y + z] += 1

    first = {}
    for m in range(1, limit + 1):
        total = 0
        for x in triangular:
            if x > m:
                break
            total += pairs[m - x]
        if 1 <= total <= required:
            first.setdefault(total, m)
    missing = sorted(set(range(1, required + 1)) - first.keys())
    if missing:
        raise ValueError(f"No positive witnesses through {limit} for counts {missing}")
    return [first[n] for n in range(1, required + 1)]


if __name__ == "__main__":
    print(witnesses(20476, 100))
