"""Direct recurrence check and exact rational example for the relaxed map."""

from fractions import Fraction


def prefix():
    f = [1, 1]
    g = [1, 1]
    h = [1, 2]
    for n in range(2, 100001):
        x = n - f[-1]
        assert 1 <= x < n
        f.append(f[x] + g[-1])
        y = n - f[n]
        assert 0 <= y < n
        g.append(g[x] + g[y])
        z = n - g[n]
        assert 0 <= z < n
        h.append(h[y] + h[z])
    a = list(range(43))
    for m in range(43, 514864):
        v, w = m - a[m - 1], m - a[m - 2]
        a.append(a[max(0, v)] + a[max(0, w)])
        assert a[-1] >= 1
        if m >= 24863:
            j, r = divmod(m - 24860, 5)
            expected = (24860*h[j], 4, 5*f[j], 5*f[j+1], 5*g[j+1])
            assert a[-1] == expected[r], m
    print("checked", len(a) - 24863, "terms, first six", a[24863:24869])


def alternating():
    a, d = Fraction(1, 2), 0
    c, e = Fraction(1, 4), Fraction(1, 40)
    for k in range(12):
        t = (d - 2*e)/(1 - a)
        m = 1/(1 + a + 2*c + d*t)
        x, y = m*(1+t), m*(1-t)
        assert y + (a+d)*x + (c-e)*(x+y) == 1
        assert x + (a-d)*y + (c+e)*(x+y) == 1
        assert 10*e == c and 0 < m
        if abs(t) > 1 or a + abs(d) > 1:
            print("first invalid pair", k, "ratio t", float(t))
            return k
        assert min(x, y, a + d, a - d) >= 0
        assert 1/(2*m*c) <= 1/c+1
        a, d, c, e = 1-m, m*t, 2*m*c, 2*m*e
        assert (d - 2*e)/(1-a) == t - 4*e/(2*m)


if __name__ == "__main__":
    prefix()
    assert alternating() is not None
