"""Cross-check the arithmetic sieve without p-adic arithmetic."""
import unittest
from fractions import Fraction
from genus_two import candidates, points, witness
from quotient_sieve import forbidden, orbit, sieve


def forward(p, s, j):
    def a(i):
        return i*(i+s) % p
    values = set(range(p))
    for i in range(-j,0):
        if not a(i):
            return False
        inv = pow(a(i),-1,p)
        values = {z*(z+a(i+1))*inv % p for z in values}
    return -a(1) % p not in values


class Quotients(unittest.TestCase):
    def test_examples(self):
        ds = {d for s,r,y in points(1000) for d in candidates(s,r,y)}
        self.assertEqual(ds, {Fraction(a,b) for a,b in
            ((5,4),(-1,63),(64,63),(676,675),(37249,36225))})
        for d in ds:
            self.assertIsNotNone(witness(d))

    def test_lattice(self):
        for sign,wanted,number in [(-1,{3,-3},6),(1,{0,2,-2,3,-3},9)]:
            m,vals,_ = sieve(sign)
            self.assertEqual((m,len(vals)),(18018000,number))
            self.assertEqual({i%720720 for i in vals},{i%720720 for i in wanted})

    def test_paths(self):
        used = {p for sign in (-1,1) for p,_,_,_ in sieve(sign)[2]}
        for p in used:
            roots = {i*i%p:i for i in range(p)}
            self.assertNotIn(0, forbidden(p,8))
            for d,j in forbidden(p,8).items():
                s = roots[d]
                self.assertTrue(forward(p,s,j) or forward(p,-s,j))

    def test_orders(self):
        used = {p for sign in (-1,1) for p,_,_,_ in sieve(sign)[2]}
        for p in used:
            rows = orbit(p)
            squares = {i*i%p for i in range(p)}
            size = 1
            for x in range(p):
                y2 = (x**3-48*x+16)%p
                size += (1 if y2==0 else 2) if y2 in squares else 0
            self.assertLess(size,1200)
            self.assertEqual(size%len(rows),0)
            self.assertEqual(len(set(rows)),len(rows))
            for x,y in rows[1:]:
                self.assertEqual((y*y-x**3+48*x-16)%p,0)

    def test_centres(self):
        for p in (11,13):
            rows = orbit(p)
            self.assertEqual(len(rows),16)
            self.assertEqual(rows[2],(8,12%p))
            self.assertEqual(rows[3],(0,4))
