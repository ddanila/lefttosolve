"""Independent forward enumeration of the clean-rise certificates."""
from fractions import Fraction
import unittest

from words import primitive, search, witness, witnesses_failure


def validate(word, p):
    """Check rootlessness and equality of the geometric root counts.

    Compose over F_p on every initial state, and over Q and F_p on the
    derivative-zero inputs of all component maps. No inverse tree is used.
    """
    u = -sum(word[:-1])
    states = set(range(p))
    critical = []
    for d in word[:-1]:
        t = u+d
        inv = pow(u, -1, p)
        states = {w*(w+t)*inv % p for w in states}
        critical.append(Fraction(-t, 2))
        critical = [x*(x+t)/u for x in critical]
        u = t
    return ((-word[-1]) % p not in states and
            all(x == -word[-1] or (x+word[-1]).numerator % p for x in critical))


def full_check(size):
    # Rebuild surviving prefixes independently, starting with pairs.
    steps = [k*k for k in range(1, size+1)]
    paths = [(a, b) for a in steps for b in steps]
    checked = set()
    for depth in range(3, 7):
        alive = []
        for path in paths:
            for e in steps:
                w = path+(e,)
                if e != path[-1]:
                    for i in range(depth-3, -1, -1):
                        key = primitive(w[i:])
                        p = witness(key)
                        if p is not None:
                            if key not in checked:
                                if not validate(key, p):
                                    raise AssertionError((key, p))
                                checked.add(key)
                            break
                    else:
                        alive.append(w)
                else:
                    alive.append(w)
        paths = alive
    if any(w[-1] != w[-2] for w in paths):
        raise AssertionError("an unexcluded change remains")
    return len(checked), len(paths)


class WordTests(unittest.TestCase):
    def test_bad_reduction(self):
        for word in [(1, 1, 9), (64, 64, 1), (1, 4, 9), (1, 4, 16, 9)]:
            for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
                if witnesses_failure(word, p):
                    self.assertTrue(validate(word, p))
        self.assertFalse(witnesses_failure((1, 4, 9), 5))

    def test_local_roots_without_rational_ancestor(self):
        word = (16384,)*3+(1089,)
        for z in range(-4, 5):  # degree eight, hence nine evaluations suffice
            x = 1 + Fraction(z, 4)
            for k in (3, 2, 1):
                x = x*(k-1-x)/k
            product = ((z-3)**2+17)*((z+3)**2+17)*(z*z+50)*(z*z-34)
            self.assertEqual(-4608**2*(x+Fraction(1089, 16384)), product)
        self.assertIsNone(witness(word))
        self.assertTrue(validate((16384,)+word, 73))

    def test_constant_survives(self):
        for n in range(2, 8):
            self.assertIsNone(witness((1,)*n))

    def test_word_depth(self):
        result = list(search(10))
        self.assertEqual([len(row[-1]) for row in result], [45, 5, 0])
        self.assertEqual(full_check(10)[1], 150)


if __name__ == '__main__':
    print("verified witnesses, survivors", full_check(50))
