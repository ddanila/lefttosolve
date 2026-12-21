"""Exact controls for aggregate loss, input gaps and signed quotients."""
from itertools import product
from math import gcd, prod
import unittest


def segment(u, v, inputs):
    assert gcd(u, v) == 1
    us, vs, gs = [u], [v], []
    for b in inputs:
        w = b*u-v
        assert w > 0
        g = gcd(w, b*v)
        u, v = w//g, b*v//g
        us.append(u)
        vs.append(v)
        gs.append(g)
    return us, vs, gs


def crossing(p, length):
    """Clean rises by three across p with an active denominator prime."""
    u = p-1 if (p-1) % 3 else p-2
    heights = [u+3*i for i in range(length+1)]
    modulus = prod(heights)
    v = modulus * (p + 3*pow(modulus, -1, p) % p) - 3
    start = v
    inputs = []
    for x in heights[:-1]:
        b, rem = divmod(v+3, x)
        assert not rem
        inputs.append(b+1)
        v *= b+1
    return heights, start, inputs


class AggregateTests(unittest.TestCase):
    def check_windows(self, u, v, inputs):
        us, vs, gs = segment(u, v, inputs)
        for m in range(len(vs)):
            h, overlap, cancel = vs[m], 1, 1
            for n in range(m, len(vs)):
                if n > m:
                    overlap *= gcd(h, inputs[n-1])
                    cancel *= gs[n-1]
                    h = gcd(h, vs[n])
                d = vs[m]//h
                self.assertEqual(h, gcd(*vs[m:n+1]))
                self.assertEqual(overlap % d, 0)
                self.assertEqual(cancel % (d*overlap), 0)
                self.assertEqual(d % gcd(vs[m], prod(us[m:n+1])), 0)
        return us, vs, gs

    def test_return_and_partial(self):
        _, vs, gs = self.check_windows(1, 6, [42, 12])
        self.assertEqual((vs, gs), ([6, 7, 84], [36, 1]))
        self.assertEqual(vs[0]//gcd(vs[0], vs[-1]), 1)
        self.assertEqual(vs[0]//gcd(*vs), 6)
        _, vs, gs = self.check_windows(1, 8, [24])
        self.assertEqual((vs, gs), ([8, 12], [16]))
        # Retention can still cost cancellation.
        _, vs, gs = self.check_windows(1, 4, [6])
        self.assertEqual((vs, gs), ([4, 12], [2]))

    def test_signed_and_gaps(self):
        signs = set()
        for u, v, digits in product(range(1, 10), range(1, 28), product((1, 2, 4), repeat=3)):
            if gcd(u, v) != 1:
                continue
            x, y = u, v
            inputs = []
            for digit in digits:
                b = y//x+digit
                inputs.append(b)
                w, z = b*x-y, b*y
                g = gcd(w, z)
                x, y = w//g, z//g
            us, vs, gs = self.check_windows(u, v, inputs)
            c = [gs[i]*us[i+1]-us[i] for i in range(3)]
            for j, b in enumerate(inputs):
                x = prod(gs[:j])*us[j]
                y = prod(gs[:j+1])*us[j+1]
                for mod in inputs[:j]+[prod(inputs[:j])]:
                    self.assertEqual((b*x-y) % mod, 0)
                    if y < 2*x and x != y:
                        self.assertLessEqual(mod, (2+min(b % mod, -b % mod))*x)
                if j == 2:
                    continue
                a, rem = divmod(b*b, gs[j])
                self.assertEqual((rem, gcd(a, us[j+1])), (0, 1))
                gap = b*b-b+1-inputs[j+1]
                self.assertEqual(a*c[j], gap*us[j+1]+c[j+1])
                if abs(c[j+1]) < us[j+1]:
                    self.assertEqual(a*c[j]//us[j+1], gap-(c[j+1] < 0))
                    if c[j]*c[j+1]:
                        signs.add((c[j] > 0, c[j+1] > 0))
        self.assertEqual(len(signs), 4)

    def test_clean_crossings(self):
        for p in (7, 13, 17, 29, 101, 1009):
            length = min(9, p//3)
            heights, v, inputs = crossing(p, length)
            us, vs, gs = self.check_windows(heights[0], v, inputs)
            self.assertEqual(us, heights)
            self.assertTrue(us[0] < p < us[1])
            self.assertEqual(gs, [1]*length)
            self.assertTrue(all(y % p == 0 for y in vs))
            self.assertTrue(all(x % p for x in us))
