"""Small exact controls for the moving tests and their limitations."""

import unittest
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, isqrt


def difference(f, n, r):
    return sum((-1) ** j * comb(r, j) * f(n + j) for j in range(r + 1))


class MovingTests(unittest.TestCase):
    def test_sparse(self):
        for k in (4, 8, 16):
            n = k * k

            def f(i, k=k):
                return sum(Fraction(comb(i, j), factorial(j)) for j in (0, k // 2, k))

            for r in (n.bit_length() + k, isqrt(n) + 1, n, 2 ** n.bit_length()):
                self.assertLess(n + r, k**3)
                # Factorial scaling keeps the large differences integral.
                self.assertEqual(
                    difference(lambda i, k=k: int(f(i) * factorial(k)), n, r), 0
                )
                self.assertEqual(
                    difference(lambda i: Fraction(1, 2**i), n, r),
                    Fraction(1, 2 ** (n + r)),
                )

    def test_stride(self):
        for p in (2, 3, 5, 7):
            x = [17]
            a = 1
            for i in range(1, p**3 + 1):
                a *= p + i
                x.append((p + i) * x[-1] - p * i)
                if i in (p, p**2, p**3):
                    self.assertEqual(
                        (difference(x.__getitem__, 0, i) - (1 - a) * x[0]) % p, 0
                    )

    def test_binary_block(self):
        for m in range(2, 11):
            values = [2**m * (m**4 + j) + 2**j for j in range(m)]
            self.assertEqual(
                len(
                    {
                        sum(s) % 2**m
                        for k in range(m + 1)
                        for s in combinations(values, k)
                    }
                ),
                2**m,
            )


if __name__ == "__main__":
    unittest.main()
