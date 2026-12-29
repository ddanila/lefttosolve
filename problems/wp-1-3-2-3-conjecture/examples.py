"""Cross-check both rank conventions on all labelled orders through five elements."""
from collections import Counter
from itertools import combinations, permutations, product


def audit(n):
    points = range(n)
    pairs = list(combinations(points, 2))
    ranks = list(permutations(points))
    chains = other = sharp = 0
    for symbols in product(range(3), repeat=len(pairs)):
        edges = {(i, j) if s == 1 else (j, i)
                 for s, (i, j) in zip(symbols, pairs) if s}
        if any((i, k) not in edges for i, j in edges for a, k in edges if j == a):
            continue
        if len(edges) == len(pairs):
            chains += 1
            continue
        other += 1
        extensions = {r for r in ranks if all(r[x] < r[y] for x, y in edges)}
        sequences = [p for p in ranks if all(p.index(x) < p.index(y) for x, y in edges)]
        assert extensions and extensions == {tuple(p.index(x) for x in points) for p in sequences}
        size = len(extensions)
        best = 0
        for x, y in pairs:
            count = sum(r[x] < r[y] for r in extensions)
            assert count == sum(p.index(x) < p.index(y) for p in sequences)
            best = max(best, min(count, size - count))
            for a, b in ((x, y), (y, x)):
                gaps = Counter(r[b] - r[a] for r in extensions)
                for k in range(1, n + 1):
                    assert gaps[k] * gaps[k + 2] <= gaps[k + 1] ** 2
        assert 3 * best >= size
        sharp += 3 * best == size
    return chains, other, sharp


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are checked.")
    for n, total in enumerate((1, 1, 3, 19, 219, 4231)):
        chains, other, sharp = audit(n)
        assert chains + other == total
        print(f"n={n}  total={total}  nonchains={other}  equality={sharp}")
