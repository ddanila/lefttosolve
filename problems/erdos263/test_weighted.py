"""Contracting filters, precision lifts and hidden sibling choices."""
from fractions import Fraction
from itertools import product
from unittest import TestCase

from branch_audit import audit, subsets
from branch_cover import refine
from higher_branch import full, mask, table
from plateau import alternating


def pulses(nmax, growing):
    # A finite prefix of precisely the triangular inputs in the note.
    w = [Fraction(3)]*((nmax+1)**3)
    for n in range(3,nmax+1):
        height = n if growing else 1
        for i in range(2*n*n):
            w[n**3+i] += Fraction(height*(2*n*n-i),n*n)
    u = [Fraction(1)]
    for x in w:
        u.append((x-u[-1])/2)
    return w,u


class Weighted(TestCase):
    def test_pulses(self):
        for growing in (True,False):
            w,u = pulses(12,growing)
            self.assertTrue(all(x>0 for x in u))
            for n in (8,10,12):
                m = n**3
                height = n if growing else 1
                self.assertLess(abs(u[m]-1), Fraction(1,100))
                self.assertGreater(u[m+1]-u[m], height*Fraction(99,100))
                for lag in range(1,32):
                    self.assertGreater(u[m+1]-u[m+1+lag], height*Fraction(1,5))
                self.assertEqual(max(w[i]-w[i+1] for i in range(m,m+2*n*n)),
                                 Fraction(height,n*n))

    def test_filters(self):
        for h in product(range(-2,3),repeat=5):
            for k in (2,3,7):
                f = [x+k*y for x,y in zip(h,h[1:])]
                if f != sorted(f):
                    continue
                self.assertGreaterEqual(min(h),min(h[:2]))
                for i in range(len(h)-2):
                    self.assertGreaterEqual(k*k*h[i+2],(k-1)*f[i]+h[i])
        # Without a dominant last coefficient, a periodic tail can remain.
        h = [(-1)**i for i in range(16)]
        self.assertEqual({x+y for x,y in zip(h,h[1:])},{0})

    def test_lift(self):
        for length in (2,3,5,8,17,32):
            _,(center,shift,offset),word = alternating(length,3)
            x,y = word[:2]
            m = y**((length+1)//2)*x**(length//2)
            s = (center*pow(2,shift,m)+offset)%m
            for i in range(length):
                u,t = word[i:i+2]
                self.assertEqual(s%t,34 if t==x else 36)
                m //= t
                s = (u*(s*s+1)//t-s)%m

    def test_patterns(self):
        self.assertEqual((full(3),full(4)),(63,2**56-1))
        self.assertTrue(subsets(3) and subsets(4))
        for p in (5,7,11,13,17,19):
            for d,t in enumerate(audit(p),3):
                self.assertEqual(table(p,d),t)
        self.assertEqual(mask(0,0,13,4),full(4))
        self.assertEqual(mask(8,0,13,3),0)

    def test_cover(self):
        ps = (5,7,11,13,17,19,31)
        for d,expected in [(3,85),(4,74)]:
            tables = {(d,p):table(p,d) for p in ps}
            for base in (-864,55296):
                self.assertEqual(tables[d,13][8],0)
                self.assertTrue(all(base*pow(5,k,13)*pow(100,-4,13)%13 == 8
                                    for k in range(0,720,4)))
            for a,base,b,j,n,live in [(4,27,2,2,90,expected),(121,-27,11,0,60,60)]:
                # Universal entries above the small period isolate the core.
                from cubic_sieve import primes
                for p in primes(97)[1:]:
                    tables.setdefault((d,p),[full(d)]*p)
                result = refine(a,base,(b,),[4],[(j,)],d,tables)
                self.assertEqual(result[1:3],(n,live))
