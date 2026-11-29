"""Count distinct eigenvalues by exact polynomial transfer matrices."""

from sympy import GF, ZZ
from sympy.polys.rings import ring


def fibonacci_word(length):
    previous, current = [1], [1, 2]
    while len(current) < length:
        previous, current = current, current + previous
    return current[:length]


def deficit(weights, domain):
    polynomials, x = ring("x", domain)
    one, zero = polynomials.one, polynomials.zero
    a, b, c, d = one, zero, zero, one
    scale = 1
    for w in weights:
        a, b, c, d = (
            (w - x) * a + c,
            (w - x) * b + d,
            w * (c - x * a),
            w * (d - x * b),
        )
        scale *= w
    common = (a - scale).gcd(b).gcd(c).gcd(d - scale)
    return common.degree()


def main():
    weights = fibonacci_word(576)
    expected = dict(zip(
        (12, 20, 32, 33, 52, 53, 84, 106, 136, 220, 356),
        (3, 5, 8, 1, 13, 1, 21, 1, 34, 55, 89),
    ))
    expected[576] = 144
    sizes = (*range(3, 401), 576)
    for n in sizes:
        prefix = weights[:n]
        upper = deficit(prefix, GF(65537))
        # The top-left entry minus the scale has unit leading coefficient.
        # So reduction modulo this prime preserves the degree of any common factor.
        actual = deficit(prefix, ZZ) if upper else 0
        assert actual == expected.get(n, 0), (n, actual)
    print(f"Verified {len(sizes)} sizes, including n=576 with deficit 144")


if __name__ == "__main__":
    main()
