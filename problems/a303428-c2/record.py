"""Reproduce the record case at n = 23,493,825,040 by trial division."""
from math import isqrt

N = 23_493_825_040


def obstruction(m):
    """Return a prime congruent to 3 mod 4 with odd valuation, or zero."""
    d = 2
    while d*d <= m:
        if m % d == 0:
            power = 0
            while m % d == 0:
                m //= d
                power += 1
            if (power & 1) and d % 4 == 3:
                return d
        d += 1 if d == 2 else 2
    return m if m % 4 == 3 else 0


def main():
    powers = [1]
    while powers[-1]*3 < N:
        powers.append(powers[-1]*3)
    shifts = sorted((p+q, u, v) for u, p in enumerate(powers)
                    for v, q in enumerate(powers) if u <= v and p+q <= N)
    good = []
    for i, (s, u, v) in enumerate(shifts, 1):
        m = 3*(N-s)+2
        if not obstruction(m):
            good.append((i, u, v, s, m))
    print("Admissible shifts", len(shifts), "representable", len(good))
    rank, u, v, s, m = good[0]
    assert rank == 161 and s == 129142350
    x = next(x for x in range(isqrt(m)+1) if isqrt(m-x*x)**2 == m-x*x)
    y = isqrt(m-x*x)
    a, b = sorted(((z if z % 3 == 2 else -z)+1)//3 for z in (x, y))
    assert a*(3*a-2) + b*(3*b-2) + 3**u + 3**v == N
    print("First rank", rank, "witness", a, b, u, v, "norm", m)
    print("Other ranks", [z[0] for z in good[1:]])


if __name__ == "__main__":
    main()
