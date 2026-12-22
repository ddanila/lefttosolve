import unittest
from math import gcd
from quadratic_cover import verify, witness
from smooth_cover import exclusions, primes, sieve
from event_control import construct
from singleton import determinant


class Events(unittest.TestCase):
    def test_signed_cover(self):
        for s in (-1, 1):
            for k in range(24):
                self.assertTrue(verify(s,k,*witness(s,k)))
        self.assertFalse(verify(-1,2,241,86,4))

    def test_lifts(self):
        tables = {p: exclusions(p) for p in primes(1000)}
        for q, counts in [(3,[252,230,92,2,2,0]), (5,[168,140,172,8,2,0]),
                          (7,[264,422,296,20,8,0])]:
            self.assertEqual([len(a) for m,n,a in sieve(q,tables)],counts)

    def test_forward(self):
        # Independent propagation by actual modular division.
        for p in primes(1000):
            if all(pow(2,30240,p) != 1 or pow(q,30240,p) != 1 for q in (3,5,7)):
                continue
            for c,(r,j) in exclusions(p).items():
                a = [(4*i*i-1+c) % p for i in range(r-j,r+2)]
                self.assertEqual(a[-2],0)
                reach = set(range(p))
                for x,y in zip(a[:j],a[1:j+1]):
                    inv = pow(x,-1,p)
                    reach = {v*((v+y)*inv % p) % p for v in reach}
                self.assertNotIn(-a[-1] % p,reach)

    def test_bad_period(self):
        with self.assertRaises(ValueError):
            list(sieve(3,{},(2,3)))

    def test_control(self):
        for edges in (3,4,5):
            n,Y,B = construct(edges,12)
            self.assertTrue(all(gcd(x,y)==1 for i,x in enumerate(Y) for y in Y[i+1:]))
            self.assertTrue(all(determinant(Y[i:i+5]) for i in range(edges-2)))
            for i,b in enumerate(B[:-1]):
                self.assertEqual(b*b*Y[i]+Y[i+2],(b+B[i+1])*Y[i+1])
                v = b*Y[i]-Y[i+1]
                self.assertEqual(gcd(v*b,Y[i+1]),1)
                A = 1 << (1 << (n+i))
                self.assertLess(abs(A-b)*4096,A)

    def test_quadratic(self):
        for a in range(-10,11):
            self.assertEqual(determinant([a*i*i+3*i-2 for i in range(5)]),-8*a**3)
