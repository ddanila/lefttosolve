"""Sample the four smooth transitions without calling Lean.

Use a uniform midpoint rule on each unit transition and propagate the
primitive by integration. Between transitions it is exactly affine.
Only the Lean file proves the strict gap.
"""
from math import exp, isclose


def transition(x):
    # S = logistic(-1/x + 1/(1-x)). Evaluate without overflow.
    w = 1/(1-x) - 1/x
    t = exp(-abs(w))
    s = (1 if w >= 0 else t) / (1+t)
    return s, t/(1+t)**2 * (1/x**2 + 1/(1-x)**2)


def solve(n):
    value = slope = x = 0
    f = first = second = 0
    for start, jump in [(0, 1), (100, -2), (300, 2), (400, -1)]:
        length = start - x
        end = value + length*slope
        if value*end >= 0:
            f += length*(abs(value) + abs(end))/2
        else:
            f += (value**2 + end**2)/(2*abs(slope))
        value = end
        first += abs(slope)*length
        for i in range(n):
            t, d = transition((i+0.5)/n)
            v = slope + jump*t
            f += abs(value + v/(2*n))/n
            value += v/n
            first += abs(v)/n
            second += abs(jump*d)/n
        x = start + 1
        slope += jump
    if slope or abs(value) > 1e-8:
        raise ArithmeticError("support check failed")
    return f, first, second


if __name__ == "__main__":
    coarse = solve(2048)
    fine = solve(16384)
    for a, b in zip(coarse, fine):
        if not isclose(a, b, rel_tol=1e-8):
            raise ArithmeticError((a, b))
    f, g, h = fine
    if not (0 < f <= 23000 and g >= 396 and isclose(h, 6) and f*h < g*g):
        raise ArithmeticError(fine)
    print(f"L1 norms {f:.8f} {g:.8f} {h:.8f}")
    print(f"Strict gap verified numerically {g*g - f*h:.6f}")
