"""Mixed exponent diagnostic on a smooth product of tapered cosines.

Weights include every period in each direction and the two transition
strips. This is floating-point quadrature, separate from the Lean proof.
"""
from fractions import Fraction
from math import exp, fsum, hypot, isclose, log

from plane import samples


def three_norms(q, p, r, size, periods):
    grid = samples(size, periods)
    # samples() divides 1D weights by the number of periods.
    value = (periods * fsum(w * abs(x)**q for x, _, _, w in grid)) ** (2/q)
    grad_rows, hess_rows = [], []
    for a, b, c, u in grid:
        grad, hess = [], []
        for d, e, f, v in grid:
            grad.append(v * hypot(a*e, b*d)**p)
            xx, yy, xy = c*d, a*f, b*e
            op = (abs(xx + yy) + hypot(xx - yy, 2*xy))/2
            hess.append(v * op**r)
        grad_rows.append(u * fsum(grad))
        hess_rows.append(u * fsum(hess))
    return (value, (periods**2 * fsum(grad_rows)) ** (1/p),
            (periods**2 * fsum(hess_rows)) ** (1/r))


def check(q, p, r, periods):
    reciprocal = (1/q - 1/p + Fraction(1, 2))/(1/q - 1/r + 1)
    raw = (q - p + Fraction(1, 2))/(q - r + 1)
    assert 1 < q < r < p and Fraction(1, 2) < reciprocal < 1 and 0 < raw < 1
    assert 1/p - Fraction(1, 2) == (1-reciprocal)/q + reciprocal*(1/r - 1)
    assert p - Fraction(1, 2) == (1-raw)*q + raw*(r - 1)
    low, high = (three_norms(float(q), float(p), float(r), n, periods) for n in (180, 360))
    assert all(isclose(a, b, rel_tol=1e-4) for a, b in zip(low, high))
    print(f"q = {q}, r = {r}, p = {p}, periods = {periods}")
    print("Norms", " ".join(f"{a:.8f}" for a in high))
    a, b, c = map(log, high)
    for name, weight in (("Reciprocal", reciprocal), ("Raw", raw)):
        ratio = exp(b - (1 - weight)*a - weight*c)
        print(f"{name} weight {weight}   ratio {ratio:.7f}")
        assert ratio > 1


if __name__ == "__main__":
    check(Fraction(2001, 1000), Fraction(201, 100), Fraction(401, 200), 10000)
