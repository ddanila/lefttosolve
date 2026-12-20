"""Independent forward and backward checks of forced suffixes."""
import unittest
from mergers import primes, protected, suffix
from runs import predecessors
from test_reduced import block, step


class MergerTests(unittest.TestCase):
    def test_from_accepted_starts(self):
        for p in primes(300):
            w = set(predecessors(p))
            last = 0
            for i in range(1, p):
                if w != {p-1}:
                    last = i
                w = {v*(i+1+v)*pow(i, -1, p) % p for v in w}
            self.assertEqual(w, {p-1})
            self.assertEqual(suffix(p), p-1-last)

    def test_discriminant(self):
        for p in primes(300):
            for k in range(1, p-1):
                # Can phase -k be entered with w=k?
                allowed = {w*(w-k)*pow(-k-1, -1, p) % p for w in range(1, p)}
                self.assertEqual(k in allowed, pow(-k*(3*k+4), (p-1)//2, p) != p-1)
                if protected(p, k):
                    self.assertGreaterEqual(suffix(p), k)
        self.assertTrue(protected(31, 8))
        self.assertFalse(protected(31, 9))
        self.assertEqual(suffix(31), 11)
        self.assertEqual(suffix(19), 18)

    def test_aligned_windows(self):
        # Deliberately change the seed with the power. The local identities
        # and a dyadic window can all hold simultaneously.
        for d in range(1, 8):
            for exponent in (2, 3, 4):
                modulus = 31**exponent
                u = modulus-5*d
                rows = list(block(8, 6, u, d))
                self.assertEqual(rows[5][0], modulus)
                for i, (x, v, b, A) in enumerate(rows):
                    self.assertEqual(step(x, v, b), (x+d, v*b, 1))
                    if 1 <= i < 5:
                        self.assertEqual(b % modulus, 1)
                        self.assertEqual((v+d) % modulus, 0)
                    self.assertLess(8*abs(b-A), A)

    def test_power_lift(self):
        # If z vanishes modulo p, z' vanishes modulo p^a precisely when z does.
        for p in (5, 7, 13, 19, 31):
            for k in range(1, p-1):
                mod = p**3
                u = -3*k
                for z in range(0, mod, p):
                    nxt = z*(u-3+z)*pow(u, -1, mod) % mod
                    self.assertEqual(nxt == 0, z == 0)
            # At k=p-1 the extra factor need no longer be a unit.
            u, z = -3*(p-1), p
            self.assertEqual(z*(u-3+z) % (p*p), 0)


if __name__ == '__main__':
    unittest.main()
