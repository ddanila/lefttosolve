"""Cross-check exact-support pruning with one-based requests and explicit extra blocks."""

from itertools import combinations, combinations_with_replacement

from density import extensions


def feasible(support, period):
    singles = set(support).intersection(range(1, 10))
    if len(singles) == 9 or not singles:
        return False
    peak = max(singles)
    if peak < 8 or (1 not in singles and (peak != 9 or 3 not in singles)):
        return False
    for d in set(range(2, 9)) - singles:
        if peak + d - 1 < 10 or d + 1 not in singles:
            return False

    def weight(a):
        return a - int(str(a)[0])

    deficit = 45 * period // 100 - sum(map(weight, support))
    extras = combinations_with_replacement(set(map(weight, support)), period // 10 - len(support))
    return any(sum(extra) == deficit for extra in extras)


if __name__ == "__main__":
    for (period, size), expected in {
        (120, 12): (99, 24),
        (140, 12): (610, 185),
        (140, 13): (99, 48),
        (140, 14): (0, 0),
    }.items():
        candidates = [s for s in combinations(range(1, 19), size) if feasible(s, period)]
        counts = len(candidates), sum(bool(extensions(s)) for s in candidates)
        print(period, size, *counts)
        if counts != expected:
            raise ValueError((period, size, counts, expected))
