"""Exclude degree-two collisions with the surviving odd degrees through 65."""

from fractions import Fraction
from math import comb, isqrt, lcm


def add(left, right):
    result = list(left)
    result.extend([0] * max(0, len(right) - len(left)))
    for index, coefficient in enumerate(right):
        result[index] += coefficient
    return result


def subtract(left, right):
    return add(left, [-coefficient for coefficient in right])


def square(poly):
    result = [0] * (2 * len(poly) - 1)
    for i, a in enumerate(poly):
        for j, b in enumerate(poly):
            result[i + j] += a * b
    return result


def evaluate(poly, x):
    result = 0
    for coefficient in reversed(poly):
        result = result * x + coefficient
    return result


def positive_on_tail(poly, start):
    """Certify positivity by expanding in powers of x - start."""
    for i in range(len(poly)):
        shifted = sum(
            poly[j] * comb(j, i) * start ** (j - i)
            for j in range(i, len(poly))
        )
        if shifted < 0 or (i == 0 and shifted == 0):
            return False
    return True


def tail_bound(poly):
    """Find a certified tail on which this even-degree polynomial is nonsquare."""
    degree = (len(poly) - 1) // 2
    leading = isqrt(poly[-1])
    assert len(poly) == 2 * degree + 1 and leading ** 2 == poly[-1]
    root = [Fraction(0)] * degree + [Fraction(leading)]
    for i in range(degree - 1, -1, -1):
        root[i] = (poly[degree + i] - square(root)[degree + i]) / (2 * leading)

    denominator = lcm(*(coefficient.denominator for coefficient in root))
    delta = Fraction(1, denominator)
    lower = add(root, [-delta])
    upper = add(root, [delta])
    error = subtract(poly, square(root))
    while error and error[-1] == 0:
        error.pop()
    assert error
    if error[-1] < 0:
        error = [-coefficient for coefficient in error]

    # On a certified tail, sqrt(poly) lies strictly between lower and
    # upper and differs from root. At an integer argument no other
    # integer can lie within delta of root.
    tests = [lower, subtract(poly, square(lower)), subtract(square(upper), poly), error]
    integer_tests = []
    for test in tests:
        scale = lcm(*(Fraction(coefficient).denominator for coefficient in test))
        integer_tests.append([int(scale * coefficient) for coefficient in test])

    start = 2
    while not all(positive_on_tail(test, start) for test in integer_tests):
        start *= 2
    lo, hi = 2, start
    while lo < hi:
        mid = (lo + hi) // 2
        if all(positive_on_tail(test, mid) for test in integer_tests):
            hi = mid
        else:
            lo = mid + 1
    return lo


def check_prefix(poly, stop):
    possible = bytearray(b"\x01") * stop
    for modulus in (16, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        squares = {i * i % modulus for i in range(modulus)}
        for residue in range(min(stop, modulus)):
            if evaluate(poly, residue) % modulus not in squares:
                possible[residue::modulus] = bytes((stop - 1 - residue) // modulus + 1)
    checked = 0
    for x in range(2, stop):
        if possible[x]:
            value = evaluate(poly, x)
            assert isqrt(value) ** 2 != value, x
            checked += 1
    return checked


def main():
    for base in range(0, 16, 2):
        previous, current = 1, base
        for r in range(1, 17):
            following = (base * current - previous) % 16
            if (current - previous) % 16 in (1, 9) and (following + current) % 16 in (1, 9):
                assert r % 4 in (0, 3)
            previous, current = current, following
        assert (previous, current) == (1, base)

    # Build G_r(2x). The modulo-16 obstruction leaves only r = 0 or 3
    # modulo four. Of the two coprime factors of G_(2r+1) + 1, check
    # the one of even degree.
    previous, current = [1], [0, 2]
    for r in range(1, 33):
        following = subtract([0] + [2 * c for c in current], previous)
        if r % 4 in (0, 3):
            if r % 2 == 0:
                factor = subtract(current, previous)
            else:
                factor = add(following, current)
            cutoff = tail_bound(factor)
            checks = check_prefix(factor, cutoff)
            print(f"degree {2 * r + 1}: tail from x={cutoff}, exact prefix checks {checks}")
        previous, current = current, following


if __name__ == "__main__":
    main()
