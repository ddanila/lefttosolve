"""One-based cross-check for the C++ traversal on up to eight symbols."""

from itertools import combinations


def first(x):
    return int(str(x)[0])


def check(symbols):
    following = {a: [b for b in symbols if first(a) <= b <= first(a) + 9]
                 for a in symbols}
    starts = min(([(a, b, d) for b in following[a] if first(b) + d in symbols]
                  for a in symbols for d in range(10)), key=len)
    count = deepest = 0

    def visit(a, b, last, depth):
        nonlocal count, deepest
        count += 1
        deepest = max(deepest, depth)
        if depth >= 100:
            raise ValueError(f"Unresolved set {symbols}")
        for d in ([(last[a] + 1) % 10] if a in last else range(10)):
            c = first(b) + d
            if c in symbols:
                visit(b, c, {**last, a: d}, depth + 1)

    for a, b, d in starts:
        visit(b, first(b) + d, {a: d}, 1)
    return count, deepest


if __name__ == "__main__":
    for n in range(1, 9):
        trials = [check(s) for s in combinations(range(1, 19), n)]
        summary = (sum(c > 0 for c, _ in trials), sum(c for c, _ in trials),
                   max(t for _, t in trials))
        print(n, len(trials), *summary)
        if summary != ((86, 773950, 35) if n == 8 else (0, 0, 0)):
            raise ValueError("Counts differ from orbits.cpp")
