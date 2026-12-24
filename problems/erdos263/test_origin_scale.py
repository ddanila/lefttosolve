import unittest
from itertools import product

from branch_sieve import campaign, chart, common, projection, signs
from scale_replay import multi, origins, third


def independent(p, r):
    # No field factorization, trace equation or square root algorithm.
    out = {}
    for u, v in product(range(p), repeat=2):
        if ((u+1)**2*(4*u+1)+27*v*v) % p != r:
            continue
        def value(i):
            return (i**3+u*i+v) % p
        states = set(range(1, p))
        for i in range(p*p):
            a, b, c = map(value, (i,i+1,i+2))
            states = {y for y in range(1,p) if any(
                (a*x*x+c-b*(x+y)) % p == 0 for x in states)}
            if not states:
                break
        if not states:
            continue
        assert all(value(i) for i in range(p))

        def times(x, y):
            a,b,c = x
            d,e,f = y
            return ((a*d-v*(b*f+c*e)) % p,
                    (a*e+b*d-u*(b*f+c*e)-v*c*f) % p,
                    (a*f+b*e+c*d-u*c*f) % p)

        def norm(t):
            a,b,c = t
            d,e,f = times(t,(0,1,0))
            g,h,i = times(t,(0,0,1))
            return (a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)) % p

        sq = {j*j % p for j in range(p)}
        s = ((u+1)**2 % p, -9*v % p, -3*(u+1) % p)
        y = (-1-u,3,-3)
        out[u,v] = set()
        for t in product(range(p),repeat=3):
            if times(t,t) != s:
                continue
            h = tuple((a+4*b) % p for a,b in
                      zip(times(y,y),times((-8-2*u,12,-6),t)))
            if norm(h) in sq:
                out[u,v].add(norm(t)*pow(r,-1,p) % p)
    return out


class TestScale(unittest.TestCase):
    def test_origins(self):
        self.assertEqual(origins(), (21,115))

    def test_lag(self):
        for degree in (2,3,4):
            w = [(i+10)**degree+(-1)**i*(i+10) for i in range(100)]
            for l in range(1,10):
                multi(w, 7, l)
            h = third(w)
            self.assertTrue(any(x > y for x,y in zip(h,h[1:])))
            self.assertEqual(all(x < y for x,y in zip(h,h[2:])), degree == 4)

    def test_sign(self):
        self.assertEqual(independent(11,9), {(5,3):{1}, (5,8):{1}})
        self.assertEqual(independent(19,2), {(7,1):{18}, (7,18):set(),
                                            (14,9):{18}, (14,10):{18}})
        self.assertEqual(projection(11)[9], {1})
        self.assertEqual(projection(19)[2], {-1})
        self.assertEqual(signs(0,0,11), {-1,1})
        self.assertEqual(common((4,-33,86,-70)), {-1})

    def test_periods(self):
        self.assertEqual(chart(4,27,2,14), (27720,6930,6776))
        self.assertEqual(chart(121,-27,11,12), (18480,4620,4620))
        self.assertEqual(campaign(), (586,210,24165,22450,210))
