"""Cross-check the plane counterexample by direct integration.

Use a period of cos(x), both mirrored transition intervals and their
weights to integrate the product on the entire support. No derivatives
or numerical results are imported from Lean.
"""
from math import cos, fsum, hypot, isclose, pi, sin

from waves import edge


def samples(size, periods):
    middle = []
    end = []
    for i in range(size):
        y = (i + 0.5)/size
        x = 2*pi*y
        middle.append((cos(x), -sin(x), -cos(x), 2*pi/size))
        # The two ends differ only in the sign of the first derivative,
        # which does not affect the integrands in this test.
        end.append((*edge(y, 0), 2/(periods*size)))
    return middle + end


def integrate(size, periods):
    # All one-dimensional squared norms are divided by periods.
    grid = samples(size, periods)
    a, b, c = [fsum(row[k]**2*row[3] for row in grid) for k in range(3)]
    gain = fsum(max(0, min(abs(u), abs(w))-abs(v))**2*t for u, v, w, t in grid)

    def curvature(x):
        u, v, w, t = x
        out = []
        for f, g, h, k in grid:
            # Operator norm of the real symmetric two by two Hessian.
            d, e, r = w*f, v*g, u*h
            op = (abs(d+r)+hypot(d-r, 2*e))/2
            out.append(k*op**2)
        return t*fsum(out)

    energy = fsum(map(curvature, grid))
    if not (energy + gain**2 <= 2*a*c + 2*b**2):
        raise ArithmeticError("Hessian estimate failed")
    return 2*b/energy**0.5, 2*b*b + gain**2 - 2*a*c


def main():
    for n in (1, 100, 10000):
        a, b = integrate(128, n)
        ratio, gap = integrate(512, n)
        if not (isclose(a, ratio, rel_tol=3e-4) and isclose(b, gap, rel_tol=2e-3)):
            raise ArithmeticError((n, a, b, ratio, gap))
        print(f"Periods {n:5}   Ratio {ratio:.7f}   Sufficient gap {gap:.6f}")
    limit = 1/(0.5 + 2/pi**2)**0.5
    print(f"Periodic limiting ratio {limit:.7f}")
    if not (1 < ratio and gap > 0 and abs(limit-ratio) < 0.01):
        raise ArithmeticError((ratio, gap, limit))


if __name__ == "__main__":
    main()
