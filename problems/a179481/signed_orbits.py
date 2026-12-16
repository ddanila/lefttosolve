"""Finite checks for the all-scale record criterion in README.md."""
from math import gcd

COFACTORS = (67, 83, 103, 107, 131, 163, 199, 227, 271, 347, 443, 563,
             719, 907, 1151, 1447, 1847)


def check_modulus(m):
    units = {i for i in range(1, m // 2 + 1) if gcd(i, m) == 1}
    orbit = set()
    t = 1
    while t not in orbit:
        orbit.add(t)
        t = min(2*t, m-2*t)
    assert t == 1 and orbit <= units
    x = 1
    visited = set()
    while x not in visited:
        visited.add(x)
        y = m-x
        x = y // (y & -y)
    assert x == 1 and visited == {u for u in orbit if u % 2}
    if orbit != units:
        assert 16 * len(visited) <= 3*m + 8
    return len(visited), orbit == units


def main():
    bound = 29 * COFACTORS[0]
    best = records = 0
    for m in range(3, bound + 1, 2):
        period, full = check_modulus(m)
        if period > best:
            assert full, (m, period)
            best = period
            records += 1
    print(records, "strict records through", bound, "all full")
    assert pow(2, 28, 29**2) == 30
    for q, nxt in zip(COFACTORS, COFACTORS[1:] + (bound,)):
        assert all(q % d for d in range(2, q))
        assert q != 29 and (q-1) % 29
        period, full = check_modulus(29*q)
        assert full and period == 7*(q-1)
        assert q < nxt and 16*period >= 3*29*nxt + 8
    print(len(COFACTORS), "intervals verified through", 29*bound)


if __name__ == "__main__":
    main()
