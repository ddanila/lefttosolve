from fractions import Fraction
from itertools import product
from math import exp, isqrt, sqrt
from unittest import TestCase

from cancellation import adaptive, drops, pivots, replay
from deep_branch import Shapes, CORE
from higher_branch import table


def difference(x,r,l=1):
    for _ in range(r):
        x = [b-a for a,b in zip(x,x[l:])]
    return x


class Cancellation(TestCase):
    def test_origins(self):
        self.assertEqual(replay(),(21,270))

    def test_pivots(self):
        for word in product((1,2,3),repeat=5):
            for d in (1,2,3):
                n = len(word)-d+1
                expected = set()
                for s in product((-1,0,1),repeat=n):
                    if any(s) and not sum(s) and all(
                            sum(x*y for x,y in zip(s,word[k:]))==0 for k in range(d)):
                        expected.add(next(j for j,x in enumerate(s) if x))
                self.assertEqual(set(pivots(word,d)),expected)

    def test_dyadic(self):
        f = [Fraction((i+10)**4+(-1)**i*(i+10)**2)+Fraction(1,2**i)
             for i in range(10,22)]
        self.assertFalse(pivots(f,1))

    def test_adaptive(self):
        for n in (16,64,256):
            u = adaptive(n)*2
            weights = [2,3,4,5,7]
            self.assertLessEqual(max(drops(u,weights)),Fraction(24,7*n))
            for a in weights:
                self.assertGreaterEqual(max(drops(u,[a])),Fraction(5,7))
            for l in range(1,n):
                self.assertGreater(u[1]-u[1+l],Fraction(4,5))

    def test_upward(self):
        # Minus the pulse plus a linear trend of slope 1/n.
        # All constant filters retain large upward steps.
        for n in (16,64,256):
            v = adaptive(n)*2
            y = [x-Fraction(i,n) for i,x in enumerate(v)]
            self.assertLessEqual(max(drops(y,[2,7])),Fraction(12,n))
            for a in range(2,8):
                self.assertGreaterEqual(max(drops(y,[a])),Fraction(5,7))

    def test_minimum(self):
        for x,y,z,t in product(range(-3,4),repeat=4):
            for a in (2,3,4,5,7):
                if x+a*y<=y+a*z:
                    self.assertLessEqual(min(x,y),min(y,z))
                    if y>x:
                        self.assertLess(min(x,y),min(y,z))
            if x+2*y+3*z<=6*t:
                self.assertGreaterEqual(t,min(x,y,z))
                if z>min(x,y,z):
                    self.assertGreater(t,min(x,y,z))

    def test_scales(self):
        # Polynomial, oscillatory and floor(exp(c sqrt n)) models.
        for f in [lambda i:i**4, lambda i:i**7, lambda i:i**5+(-1)**i*i**3,
                  lambda i:int(exp(sqrt(i))),lambda i:i*i+int(isqrt(i)**2==i)]:
            x = [f(i) for i in range(1,201)]
            for r in (3,4,5):
                for l in (1,2,4,8,16):
                    a = difference(x,r)
                    for _ in range(r):
                        a = [sum(a[j:j+l]) for j in range(len(a)-l+1)]
                    self.assertEqual(a,difference(x,r,l))
                    self.assertLessEqual(abs(a[0]),2**(r-1)*max(x[:r*l+1:l]))

    def test_masks(self):
        for d in (3,4):
            shapes = Shapes(d)
            for p in CORE:
                self.assertEqual([shapes.decode(m) for m in shapes.table(p)],table(p,d))
