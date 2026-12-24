import unittest
from math import prod
from moving_phase import check, crt, examples, phase


class Moving(unittest.TestCase):
    def test_examples(self):
        degrees, classes = [], set()
        for label, word in examples():
            s = crt(word)
            self.assertIsNotNone(s)
            check(word, s)
            if label.startswith('period'):
                r = int(label.split()[1])
                d, a, t = phase(word[:r])
                degrees.append(d)
                self.assertEqual(phase(word[:-2]), (d, a, t))
                self.assertEqual(a**d*prod(p**e for p, e in t), prod(x**(2**j) for j, x in enumerate(reversed(word[:r]))))
            elif label.startswith('alternating'):
                classes.add(phase(word[:2])[2])
            else:
                self.assertEqual(sum(word[j] != word[j % 2] for j in range(len(word))), 1)
        self.assertEqual(degrees, [2**r-1 for r in range(2, 13)])
        self.assertEqual(len(classes), 4)

    def test_scaling(self):
        for x, y in [(27, 64), (109**3, 113**3), (229, 233)]:
            d, a, t = phase([x, y])
            self.assertEqual(phase([13*x, 13*y]), (d, 13*a, t))
            self.assertEqual(d, 1 if x != 229 else 3)

    def test_tamper(self):
        word = [277, 293]*6
        s = crt(word)
        check(word, s)
        with self.assertRaises(AssertionError):
            check(word, 0)
        with self.assertRaises(AssertionError):
            check(word, s, n=5)
