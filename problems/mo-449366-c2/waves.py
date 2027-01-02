"""Numerical cross-check of the third harmonic, orders and compact cutoffs.

Only Lean proves the theorems. This script uses no proof file, external
module or numerical integration library. The midpoint quadrature avoids
the zeros of cosine. The cutoff computation works on one period and
the two edges, even when the number of periods is large.
"""

from math import copysign, cos, exp, fsum, isclose, log, pi, sin


EXPONENTS = (1, 1.25, 1.5, 1.99, 2, 2.01, 2.5, 3, 4, 8)


def phases(resolution):
    return tuple((cos(x), cos(3*x)) for i in range(resolution)
                 for x in [2*pi*(i+0.5)/resolution])


def moment(grid, p, t):
    return (2*pi/len(grid))*fsum(abs(x + t*y)**p for x, y in grid)


def check_slope(grid, p):
    h = 1e-5
    actual = (log(moment(grid, p, h)) - log(moment(grid, p, -h))) / (2*h)
    target = p*(p-2)/(p+2)
    if not isclose(actual, target, abs_tol=1e-6):
        raise ArithmeticError((p, actual, target))
    return abs(actual-target)


def check_orders(grid, p, m):
    # For p=2 the pure cosine is optimal. Every nonzero perturbation
    # falls strictly below 1. On either side of 2 the chosen sign wins.
    t = -copysign(1e-4/3**m, (p-2)*(-3)**m)
    u = [log(moment(grid, p, t*(-3)**k))/p for k in range(m+1)]
    for j in range(1, m):
        gap = m*u[j] - ((m-j)*u[0] + j*u[m])
        if (p == 2 and gap >= -1e-10) or (p != 2 and gap <= 1e-10):
            raise ArithmeticError((p, j, m, t, gap))


def edge(y, t):
    """Values at x = 2*pi*n + y for y in (0,1). The left end is mirrored."""
    # S(1-y) equals the logistic of w.
    w = 1/y - 1/(1-y)
    u = exp(-abs(w))
    s = (1 if w >= 0 else u)/(1+u)
    d = -1/y**2 - 1/(1-y)**2
    dd = 2/y**3 - 2/(1-y)**3
    ds = u/(1+u)**2*d
    dds = u/(1+u)**2*(dd + (1-2*s)*d**2)
    g = cos(y) + t*cos(3*y)
    dg = -sin(y) - 3*t*sin(3*y)
    ddg = -cos(y) - 9*t*cos(3*y)
    return s*g, s*dg + ds*g, s*ddg + 2*ds*dg + dds*g


def compact_ratio(grid, p, t, n):
    size = len(grid)
    samples = [edge((i+0.5)/size, t) for i in range(size)]
    energies = [
        moment(grid, p, t*(-3)**k) + 2*fsum(abs(row[k])**p for row in samples)/(n*size)
        for k in range(3)
    ]
    a, b, c = energies
    return (b*b/(a*c))**(1/p)


def main():
    grid = phases(16384)
    error = max(check_slope(grid, p) for p in EXPONENTS)
    print(f"Maximum slope error {error:.3g}")
    orders = 0
    for p in EXPONENTS:
        for m in range(2, 11):
            check_orders(grid, p, m)
            orders += m-1
    print(f"Checked {orders} periodic triples")
    coarse = phases(4096)
    for p in (1, 1.5, 2, 3, 4):
        t = 0 if p == 2 else -copysign(0.001, p-2)
        n = 10**7
        r = compact_ratio(grid, p, t, n)
        if not isclose(r, compact_ratio(coarse, p, t, n), abs_tol=1e-7):
            raise ArithmeticError((p, t, r))
        if (p == 2 and not 0.999 < r < 1) or (p != 2 and r <= 1):
            raise ArithmeticError((p, t, r))
        print(f"Compact example p={p:g}, t={t:g}, n={n}, ratio={r:.10f}")


if __name__ == "__main__":
    main()
