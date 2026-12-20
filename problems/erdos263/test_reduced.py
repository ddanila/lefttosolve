"""Exact controls for reduced reciprocal tails and finite dyadic windows."""
from math import gcd, prod
import unittest


def step(u, v, b):
    raw = b*u - v
    assert raw > 0 and gcd(u, v) == 1
    g = gcd(raw, b*v)
    return raw // g, b*v // g, g


def block(start, length, u, d, multiple=1):
    """Least positive grid point whose terminal normalized value is >= 1."""
    assert 0 < 4*d <= u and gcd(u, d) == 1 and length > 0
    a = 1 << (1 << start)
    assert multiple > 0 and d % multiple == 0
    grid = multiple*prod(u+j*d for j in range(length+1))
    assert a*d >= 4*(u+length*d) and 4**length*grid <= d*a

    def reaches(k):
        x, v, scale = u, k*grid-d, a
        for _ in range(length):
            if v < x*scale:
                return False
            if v*u >= (u+2*d)*x*scale:
                return True
            v *= 1 + (v+d)//x
            x += d
            scale *= scale
        return v >= x*scale

    low, high = 0, (a*(u+2*d)+d)//grid + 1
    while high-low > 1:
        mid = (low+high)//2
        if reaches(mid):
            high = mid
        else:
            low = mid
    v = high*grid-d
    for j in range(length):
        x = u+j*d
        b, remainder = divmod(v+d, x)
        assert not remainder
        b += 1
        yield x, v, b, a
        v *= b
        a *= a


class ReducedTests(unittest.TestCase):
    def test_local(self):
        lost = set()
        for u in range(1, 21):
            for v in range(u+1, 80):
                if gcd(u, v) != 1:
                    continue
                for b in range(v//u+1, v//u+6):
                    w, z, g = step(u, v, b)
                    self.assertEqual(g, gcd(b*u-v, b*b))
                    c = z//w+2
                    x, _, h = step(w, z, c)
                    self.assertEqual(b*b*u+g*h*x, (b+c)*g*w)
                    for p in (2, 3, 5, 7):
                        if v % p == 0 and z % p:
                            self.assertEqual((b % p, g % (p*p)), (0, 0))
                            lost.add(p)
        self.assertEqual(lost, {2, 3, 5, 7})

    def test_square_loss_needed(self):
        # 1/6 - 1/10 = 1/15. The numerator stays fixed, but 2 is lost.
        self.assertEqual(step(1, 6, 10), (1, 15, 4))
        # One factor of two in g can still leave two in the denominator.
        self.assertEqual(step(1, 4, 6), (1, 12, 2))

    def test_composite_cost(self):
        # Exhaust short walks, allowing the same prime to disappear in stages.
        seen = set()
        def visit(u, v, initial, cancellations, depth):
            d = gcd(u, initial)
            self.assertEqual(cancellations % (d*d), 0)
            seen.add(d)
            if depth:
                for b in range(v//u+1, v//u+9):
                    w, z, g = step(u, v, b)
                    visit(w, z, initial, cancellations*g, depth-1)
        for initial in range(2, 25):
            visit(1, initial, initial, 1, 3)
            # Sharpness for every d, including prime powers.
            w, z, g = step(1, initial, initial + initial**3)
            self.assertEqual((w, z, g), (initial, 1+initial**2, initial**2))
            visit(w, z, initial, g, 0)
        self.assertTrue({4, 6, 8}.issubset(seen))

    def test_backward_gap(self):
        # Record all cancellation-free candidates for each fixed next tail.
        seen = {}
        for y in range(2, 42):
            for b in range(2, 90):
                for w in range(1, 2*y):
                    v = b*b*y - b*w
                    if gcd(v, w) == 1:
                        prior = seen.setdefault((w, v), set())
                        self.assertTrue(prior.isdisjoint((y-1, y-2)))
                        prior.add(y)
        # Gap three is possible even with both ratios tending to one.
        for y in range(6, 601, 6):
            w, b, c = y-1, 2*y+1, 2*y+4
            v = b*b*(y+3) - b*w
            self.assertEqual(step(y+3, v//b, b), (w, v, 1))
            self.assertEqual(step(y, v//c, c), (w, v, 1))

    def test_windows(self):
        for start, length, u, d in ((7, 8, 41, 1), (8, 9, 1009, 23),
                                    (8, 8, 100003, 997)):
            previous = 1
            for x, v, b, a in block(start, length, u, d):
                self.assertEqual(gcd(previous, b), 1)
                self.assertEqual(step(x, v, b), (x+d, v*b, 1))
                self.assertTrue(a <= b and (b-a)*u <= 4*d*a)
                self.assertTrue((x+d)*a*a <= v*b)
                self.assertLessEqual(v*b*u, (u+3*d)*(x+d)*a*a)
                previous *= b

    def test_negative_control(self):
        # Rounding the initial normalized value to one misses the target.
        u, d, a = 41, 1, 1 << 128
        self.assertLess(u*a*a + (u+d)*a, (u+d)*a*a)
        with self.assertRaises(AssertionError):
            list(block(2, 8, u, d))


if __name__ == '__main__':
    unittest.main()
