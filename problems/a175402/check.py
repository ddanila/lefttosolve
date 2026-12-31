"""Arithmetic checks for A175402. Standard library only, no logarithms."""
from math import prod


def tail(j, d):
    phi = 4 * 5 ** (d - 1)
    # Work modulo both prime powers. Add phi to ensure divisibility by 2**d.
    assert 81**min(j, d) >= d
    return pow(2, pow(81, j, phi) + phi, 10**d)


def blocks():
    count = 0
    for d in range(2, 10):
        for start in [d, 2 * d + 101, 10**12 + d]:
            vals = set()
            for j in range(start, start + 5 ** (d - 2)):
                v = tail(j, d)
                assert v % 100 == 52
                vals.add(v)
            assert len(vals) == 5 ** (d - 2)
            accepted = sum(all(c not in "05" for c in str(n).zfill(d)[:-2]) for n in vals)
            assert accepted == 4 ** (d - 2)
            count += len(vals)
    for j in range(2, 4):
        for d in (2, 3, 10, 25, 100):
            assert tail(j, d) == (1 << (81**j)) % (10**d)
    print("24 complete blocks,", count, "exponents")


def long_tail(width):
    # Follow the first nonzero branch, lifting by at most one stride.
    # This gives one witness without iterating over all the products.
    j, stride, ten = width, 1, 100
    v = 52
    for d in range(2, width):
        x = tail(j, d+1)
        assert x % ten == v
        if x // ten % 5 == 0:
            j += stride
            x = tail(j, d+1)
            assert x % ten == v and x // ten % 5
        v, stride, ten = x, 5*stride, 10*ten
    assert width <= j < width + stride
    value = tail(j, width)
    assert value == v and value % (1 << width) == 0
    assert len(str(value)) == width and "0" not in str(value)
    print(width, "digits ending in", value % 10**20, "index length", len(str(j)))


def two_ends():
    best, count = 0, 0
    for r in range(14):
        for s in range(9):
            e = 3**r * 7**s
            if e > 2000000 or e < 100:
                continue
            word = "2" + "3" * r + "7" * s
            assert prod(map(int, word[1:])) == e
            y = 2
            for c in word[1:]:
                y **= int(c)
            assert y == 1 << e
            k = 30103 * e // 100000
            ten = 10**k
            while y < ten:
                k, ten = k - 1, ten // 10
            assert ten <= y < 10 * ten
            count += 1
            d = 0
            while 2 * (d+1) <= k and y // (10**d) % 10 and y // ten % 10:
                d += 1
                ten //= 10
            if d > best:
                best = d
                m = word, e, k+1, y // (10*ten), y % (10**d)
                assert all("0" not in str(t) and len(str(t)) == best for t in m[-2:])
    print(count, "exact powers, longest simultaneous run", best, m)
    assert best == 35 and m[:3] == ("233333333", 6561, 1976)
    t = str(1 << 6561)
    assert "0" in t[35:-35] and "0" not in t[:35] + t[-35:]
    print("first zero from the left", t.index("0") + 1, "from the right", t[::-1].index("0") + 1)


if __name__ == "__main__":
    blocks()
    long_tail(1024)
    two_ends()
