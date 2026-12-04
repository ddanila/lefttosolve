"""Verify one reflection branch and determine its anchor parameter degree.

Run with uv run --no-project --with mpmath --with python-flint python problems/mo-244604/check_reflection.py.
The anchor degree rules out this branch in the normalized coordinates.
"""

from fractions import Fraction
from itertools import combinations, product
from math import gcd

from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly
from mpmath import iv

iv.dps = 35
interval = iv.mpf
REFLECTION = (1, 0, 5, 4, 3, 2, 7, 6, 11, 12, 13, 8, 9, 10)
VERTICES = range(14)
EDGES = {tuple(sorted((i, (i + 1) % 14))) for i in VERTICES}
EDGES |= {tuple(sorted((i, (i + 5) % 14))) for i in range(0, 14, 2)}


def unit_circle_intersection(first, second, sign):
    x, y = first
    u, v = second
    distance_squared = (u - x)**2 + (v - y)**2
    assert 0 < distance_squared < 4
    scale = sign * iv.sqrt(1 - distance_squared / 4) / iv.sqrt(distance_squared)
    return (x + u) / 2 - scale * (v - y), (y + v) / 2 + scale * (u - x)


def drawing(s):
    t = iv.sqrt(1 - s**2)
    height = t + iv.sqrt(2 * s - s**2)
    half = interval(1) / 2
    h, k = interval(3) / 5, interval(4) / 5
    p9 = unit_circle_intersection((-half, height), (-half - h, 2 * t - k), 1)
    p10 = unit_circle_intersection((-half, interval(0)), p9, -1)
    representatives = {
        0: (half, interval(0)),
        2: (s - half, t),
        3: (half, height),
        6: (half, 2 * t),
        8: (p9[0] + h, p9[1] + k),
        9: p9,
        10: p10,
    }
    for i, (x, y) in tuple(representatives.items()):
        representatives[REFLECTION[i]] = (-x, y)
    return representatives


def squared_distance(first, second):
    return sum((a - b)**2 for a, b in zip(first, second))


def closure(s):
    points = drawing(interval(s))
    return squared_distance(points[8], points[13]) - 1


def sturm_variations(polynomial, endpoint):
    first, second = polynomial, polynomial.derivative()
    signs = []
    while first:
        value = first(endpoint)
        if value:
            signs.append(value > 0)
        if not second:
            break
        first, second = second, -(first % second)
    return sum(a != b for a, b in zip(signs, signs[1:]))


def reflection_eliminant(h, k):
    context = fmpq_mpoly_ctx.get(('u', 'y', 'r', 't', 's'))
    u, y, r, t, s = context.gens()
    side_a = u**2 + y**2
    side_b = (1 - u - h)**2 + (y + k)**2
    side_c = (2 * u + h - 1)**2 + k**2
    cross = u * (y + k) - y * (1 - u - h)
    circumradius = side_a * side_b * side_c - 4 * cross**2
    circle_6 = (u + h)**2 + (y + k - 2 * t)**2 - 1
    circle_3 = u**2 + (y - t - r)**2 - 1
    radical_r = r**2 - (2 * s - s**2)
    radical_t = t**2 + s**2 - 1

    # Both resultants in u vanish at every solution. They can introduce additional roots.
    first = circumradius.resultant(circle_6, 'u')
    second = circle_6.resultant(circle_3.resultant(radical_r, 'r'), 'u')
    return first.resultant(second, 'y').resultant(radical_t, 't')


def anchor_degree(lower, upper):
    eliminant = reflection_eliminant(fmpq(3, 5), fmpq(4, 5))
    assert eliminant
    lower, upper = Fraction(lower), Fraction(upper)
    lower = fmpq(lower.numerator, lower.denominator)
    upper = fmpq(upper.numerator, upper.denominator)
    bracket_factors = []
    for factor, _ in eliminant.factor()[1]:
        degree = factor.total_degree()
        terms = factor.to_dict()
        assert all(monomial[:4] == (0, 0, 0, 0) for monomial in terms)
        polynomial = fmpq_poly([terms.get((0, 0, 0, 0, i), 0) for i in range(degree + 1)])
        assert polynomial(lower) and polynomial(upper)
        roots = sturm_variations(polynomial, lower) - sturm_variations(polynomial, upper)
        if roots:
            bracket_factors.append((degree, roots))
    assert bracket_factors == [(34, 1)], bracket_factors
    return bracket_factors[0][0]


def check_low_degree_specializations():
    # For h=s and k=t, the first intersection with sign sign(r) is exactly Jp2.
    # This follows by substituting (1/2-s, t) in the two circles and checking
    # the oriented perpendicular in unit_circle_intersection.
    outcomes = dict(disjoint=0, collision=0, nonclosure=0)
    half = interval(1) / 2
    for b in range(2, 7):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            s = interval(b*b - a*a) / (b*b + a*a)
            t = interval(2*a*b) / (b*b + a*a)
            for h_sign, k_sign, r_sign, first_sign, second_sign in product((-1, 1), repeat=5):
                if h_sign == k_sign == 1 and first_sign == r_sign:
                    outcomes['collision'] += 1
                    continue
                h, k = h_sign * s, k_sign * t
                height = t + r_sign * iv.sqrt(2*s - s**2)
                center_3 = (-half, height)
                center_6 = (-half - h, 2*t - k)
                if squared_distance(center_3, center_6) > 4:
                    outcomes['disjoint'] += 1
                    continue
                p9 = unit_circle_intersection(center_3, center_6, first_sign)
                center_0 = (-half, interval(0))
                if squared_distance(center_0, p9) > 4:
                    outcomes['disjoint'] += 1
                    continue
                x, y = unit_circle_intersection(center_0, p9, second_sign)
                p8 = (p9[0] + h, p9[1] + k)
                closure_error = squared_distance(p8, (-x, y)) - 1
                assert closure_error < 0 or closure_error > 0
                outcomes['nonclosure'] += 1
    assert sum(outcomes.values()) == 352
    print(f'Excluded all 352 special branches: {outcomes}.')


def main():
    lower, upper = '0.06892347436', '0.06892347438'
    assert closure(lower) < 0 < closure(upper)
    points = drawing(interval([lower, upper]))
    margin = interval('0.00001')
    for i, j in combinations(VERTICES, 2):
        distance_squared = squared_distance(points[i], points[j])
        assert distance_squared > margin, (i, j)
        if (i, j) not in EDGES:
            assert abs(distance_squared - 1) > margin, (i, j)

    for i, j in EDGES:
        dx, dy = (b - a for a, b in zip(points[i], points[j]))
        length_squared = dx**2 + dy**2
        for k in set(VERTICES) - {i, j}:
            hx, hy = (b - a for a, b in zip(points[i], points[k]))
            cross = dx * hy - dy * hx
            dot = dx * hx + dy * hy
            assert (
                abs(cross) > margin
                or dot < -margin
                or dot > length_squared + margin
            ), (i, j, k)
    print('Verified closure sign change, 91 pair separations, 70 nonedges and 252 segment exclusions.')
    print(f'Exact degree of the anchor parameter: {anchor_degree(lower, upper)}.')
    check_low_degree_specializations()


if __name__ == '__main__':
    main()
