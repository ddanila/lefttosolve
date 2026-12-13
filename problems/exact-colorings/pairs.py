"""Finite marked patterns for Erickson's exact-coloring problem."""

from itertools import combinations, product


def triangle(n):
    return n * (n - 1) // 2


def spectrum(n, pairs, erase, spokes):
    """Enumerate possible palette sizes by center mask and leaf count."""
    sizes = set()
    for left, right, leaves in product(range(2), range(2), range(n - 1)):
        used = {0}
        for present, color in zip((left, right, leaves), spokes):
            if present:
                used.add(color)
        total = triangle(left + right + leaves) + len(used)
        if left and right:
            lo = max(0, leaves - (n - 2 - pairs))
            hi = min(pairs, leaves // 2)
            sizes.update(total - erase - 2*j for j in range(lo, hi + 1))
        else:
            sizes.add(total)
    return sizes


def direct(n, pairs, erase, spokes):
    """Check all ordinary subsets by reading edge colors, including the tail."""
    def color(i, j):
        if j == 1 and erase:
            return 0
        if i < 2 and 2 <= j < 2 + 2*pairs:
            return (0, j ^ i)
        return (i, j)

    sizes = set()
    for mask in range(1 << n):
        vertices = [i for i in range(n) if mask >> i & 1]
        colors = {0, *(spokes[min(i, 2)] for i in vertices)}
        colors.update(color(i, j) for i, j in combinations(vertices, 2))
        sizes.add(len(colors))
    return sizes


def patterns(n):
    for k in range((n - 2)//2 + 1):
        for e in range(2):
            for a in range(2):
                for b in range(a, a+2):
                    for d in range(b+2):
                        yield n, k, e, (a, b, d)


if __name__ == "__main__":
    example = (8, 3, 0, (0, 0, 0))
    print("23 colors", sorted(direct(*example)))
    assert 8 not in direct(*example) and max(direct(*example)) == 23
    for n in range(2, 10):
        for pattern in patterns(n):
            assert spectrum(*pattern) == direct(*pattern), pattern
    missing = {c: set(range(4, (c+1)//2)) for c in range(11, 501)}
    for n in range(2, 34):
        for pattern in patterns(n):
            sizes = spectrum(*pattern)
            if max(sizes) in missing:
                missing[max(sizes)].intersection_update(sizes)
    gaps = [(c, m) for c in missing for m in sorted(missing[c])]
    print("Remaining pairs through 500 colors", len(gaps), gaps[:15])
