"""Direct enumeration of exact spatial periods and return times on words."""
from collections import Counter
from itertools import product
from math import comb


def words(n, s):
    for w in product(range(n), repeat=s):
        if all(w[i:] + w[:i] != w for i in range(1, s)):
            yield w


def table_index(w, n, r, i):
    h = 0
    for j in range(r):
        h = n * h + w[(i + j - (r - 1)) % len(w)]
    return h


def histogram(n, r, s):
    # Read each primitive word once. A word losing primitivity cannot return.
    inputs = {w: tuple(table_index(w, n, r, i) for i in range(s))
              for w in words(n, s)}
    out = Counter()
    for g in product(range(n), repeat=n**r):
        f = {w: tuple(g[h] for h in hs) for w, hs in inputs.items()}
        best = 0
        for w in inputs:
            # Search only for first return to this exact word.
            v = w
            for t in range(1, len(inputs) + 1):
                v = f.get(v)
                if v is None:
                    break
                if v == w:
                    best = max(best, t)
                    break
        out[best] += 1
    total = sum(out.values())
    assert total == n**(n**r)
    # Any real threshold reduces to an integer cutoff for the unscaled period.
    for u in range(-1, max(out) + 1):
        good = sum(c for t, c in out.items() if t <= u)
        moments = [sum(c * comb(int(t > u), j) for t, c in out.items())
                   for j in range(5)]
        assert moments == [total, total - good, 0, 0, 0]
        assert sum((-1)**j * v for j, v in enumerate(moments)) == good
    return dict(sorted(out.items()))


def check_bounds():
    # Test the exponent inequalities in §§2–6 with eta = 1/40.
    for s in range(3, 201):
        for r in range(s // 2 + 1, s):
            k = s - r
            assert k >= 1 and 2*k < s
            assert max(k + k - 1, 2*k) < s
            # 40 times each exponent, eta = 1/40.
            delta = 40*r - 20*s
            assert min(delta - 1, delta - 2, delta - 3, 40 - 2) > 0
            assert 20*s - delta // 2 > 40*k
            for t in range(1, s + 1):
                free = max(0, k + 1 - t)
                a = min(k - 1, s - 1 - t)
                if a >= 0:
                    assert free + t + a < s


def verify():
    expected = {(3, 2, 3): {0: 2025, 1: 1965, 2: 1593, 3: 7266,
                             4: 216, 5: 54, 6: 4020, 7: 12, 8: 12, 9: 1458,
                             12: 714, 15: 252, 18: 60, 21: 24, 24: 12},
                (2, 3, 4): {0: 64, 1: 33, 2: 53, 4: 82, 8: 24},
                (2, 3, 5): {0: 30, 1: 25, 2: 9, 3: 2, 4: 2, 5: 96, 6: 2,
                             10: 60, 15: 23, 20: 4, 30: 3},
                (2, 3, 3): {0: 64, 1: 44, 2: 12, 3: 112, 6: 24},
                (2, 3, 2): {0: 128, 1: 64, 2: 64}}
    for key, counts in expected.items():
        assert histogram(*key) == counts, key
    assert histogram(2, 2, 1) == {1: 12, 2: 4}
    assert histogram(1, 2, 3) == {0: 1}
    check_bounds()
    print("All five published histograms with r ≥ 2 and two boundary cases agree.")


if __name__ == "__main__":
    verify()
