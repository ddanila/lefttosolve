"""Exact rational checks for the two-frequency planar argument.

The proof in Lean uses dominated convergence, with no numerical choice of t.
Here we test a possible explicit scale, using 2 arcsin(r)/pi <= r for
0 <= r <= 1 to bound the relative area of the exceptional strip.
"""

from fractions import Fraction
from math import prod
from random import Random


def vector(r, scale):
    """Integer triple with x² + y² = d² for a rational unit vector."""
    return scale**2 - r**2, 2 * r * scale, scale**2 + r**2


def phase_check(m, rng):
    K = 4 * m
    B = K**m
    H = (1 + B)**m
    t = Fraction(B, 72 * H**2 * (8 * H + 1))
    fraction = (8 * H + 1) * t / B
    assert 0 < fraction < 1 and 2 * 36 * H**2 * fraction <= 1

    # Compare coefficients after cancelling the same factor t^2 > 0.
    assert 1 < K**2
    assert 2 + 9 * (m * B)**2 < K**2 * B**2
    for j in range(1, m):
        assert K**2 * K**(2 * j) < 1 + B**2

    # Divide the tensor by t and vary a/t across the strip boundary.
    count = 0
    for at in (0, -1, 8 * H, -8 * H - 1, 8 * H + 2, B / t):
        for bt in (-1, Fraction(1, 3), 1):
            # Test the vector giving the exact lower bound on the slice.
            x, y = at + bt, B * bt
            norm_sq = x**2 + y**2
            assert norm_sq > 0
            assert (at * x + bt * (x + B * y))**2 == norm_sq**2
            upper = x**2 + 9 * (m * B * bt)**2
            if abs(at) <= 8 * H + 1:
                upper += 36 * H**2
            assert norm_sq <= upper

            # Clear the input denominators before multiplying polynomials.
            for scale in (1, B, H):
                vec = [vector(rng.randrange(-8, 9), scale) for _ in range(m)]
                assert all(x**2 + y**2 == d**2 for x, y, d in vec)
                q = max(Fraction(abs(y), d) for x, y, d in vec)
                qn, qd = q.as_integer_ratio()
                flat = prod(x for x, y, d in vec)
                tilted = prod(x + B * y for x, y, d in vec)
                den = prod(d for x, y, d in vec)
                assert abs(flat) * (2 * qd**2) <= den * (2 * qd**2 - qn**2)
                assert abs(tilted - flat) * qd**2 <= den * qn * (m * B * qd + H * qn)
                scaled = int(3 * at) * flat + int(3 * bt) * tilted
                assert scaled**2 <= int(9 * upper) * den**2
                count += 1
    return count


if __name__ == "__main__":
    rng = Random(449366)
    orders = range(2, 41)
    checks = sum(phase_check(m, rng) for m in orders)
    print(f"Orders 2 to 40, {sum(m - 1 for m in orders)} chords, {checks} tensor evaluations")
