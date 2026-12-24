import unittest
from collections import Counter
from locked import deadline_check, endpoint, fixture, full_endpoint, next_height, trials


class Locked(unittest.TestCase):
    def test_direct(self):
        # Exhaust the index-3 input band, relaxing the height cap to see
        # repeated factors and nontrivial continuations.
        depths = Counter()
        for start in range(224, 289):
            for x in range(1, 25):
                for v in range(1, 25):
                    if v == x or not 7*x <= 8*v <= 9*x:
                        continue
                    b, y = start, [x, v]
                    for i in range(6):
                        depths[i] += 1
                        u, p = y[-2:]
                        for method in (endpoint, full_endpoint):
                            self.assertEqual(method(3, start-256, y), b % p)
                        choices = [t for t in range(1, 2*p) if t != p
                                   and 7*p <= 8*t <= 9*p and (b*b*u+t) % p == 0]
                        t = next_height(b, u, p)
                        self.assertEqual(choices, [t] if t != p and 7*p <= 8*t <= 9*p else [])
                        if not choices:
                            break
                        b = (b*b*u+t)//p-b
                        y.append(t)
        self.assertGreater(depths[2], 0)

    def test_deadline(self):
        _, y, _ = fixture()
        self.assertEqual(deadline_check(*y[:2]), 166)
        with self.assertRaises(AssertionError):
            deadline_check(y[0], y[0]+1)

    def test_lifts(self):
        counts = Counter()
        for n, q, (extra, cause, _, t) in trials():
            counts[n, extra, cause] += 1
            if q == 0:
                self.assertEqual((extra, cause), (0, 'height'))
                self.assertGreater(8*t, 9*fixture()[1][-1])
        self.assertEqual(counts, Counter({
            (450, 0, 'height'): 11, (450, 1, 'height'): 3,
            (450, 2, 'height'): 1, (450, 3, 'height'): 1,
            (900, 0, 'height'): 10, (900, 1, 'height'): 2,
            (900, 2, 'height'): 3, (900, 2, 'input'): 1,
            (1800, 0, 'height'): 10, (1800, 1, 'height'): 3,
            (1800, 2, 'height'): 2, (1800, 2, 'input'): 1}))
