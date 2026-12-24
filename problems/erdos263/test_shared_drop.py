import unittest
from shared_drop import build, verify, S


class TestSharedDrop(unittest.TestCase):
    def test_many(self):
        for m in (1, 4, 12, 22):
            y, r = build(263, m)
            self.assertLess(verify(y, r, m), S)
            self.assertEqual(sum(v < x for x, v in zip(y, y[1:])), 1)

    def test_bad(self):
        y, r = build(263)
        # Replacing the first input with 0 makes the first reserve
        # vanish modulo X_1, incompatible with X_2.
        with self.assertRaises(AssertionError):
            verify(y, [0]+r[1:])
        y[1] = y[0]
        with self.assertRaises(AssertionError):
            verify(y, r)
