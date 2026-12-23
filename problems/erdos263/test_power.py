"""Regression cases for the new determinant alternatives."""
import unittest
from event_power import data, clean, isolated, seeds


class Power(unittest.TestCase):
    def test_constant(self):
        _,d = data([10**12+i*i for i in range(12)])
        self.assertEqual(d,[-8]*8)

    def test_alternating(self):
        w = [100+5*i+(-1)**i for i in range(12)]
        _,d = data(w)
        self.assertTrue(d[0])
        self.assertEqual(d[1:],[-v for v in d[:-1]])
        self.assertTrue(all(w[i+3]-w[i+2] == w[i+1]-w[i] for i in range(9)))

    def test_growth(self):
        _,d = data([20+i+2**i for i in range(12)])
        self.assertTrue(d[0])
        self.assertEqual(d[1:],[2*v for v in d[:-1]])

    def test_isolated(self):
        self.assertEqual(isolated(),dict(windows=12005,defects=12000,isolated=12000,
                                        determinant=11997,steep=3))

    def test_seeds(self):
        self.assertEqual(seeds(),dict(windows=28,defects=28,isolated=7,determinant=28))

    def test_clean(self):
        for bits in (12,24,48,96):
            _,w,d = clean(bits)
            self.assertNotEqual(d[0]*d[2],d[1]**2)
            self.assertTrue(all(1048576*v*v > x for x,v in zip(w,d)))

    def test_strided_coefficients(self):
        from math import comb, factorial
        for degree in range(3,25):
            order = 3*degree-6
            for stride in (1,2,7):
                for b,c in ((3,-1),(-7,2),(0,1)):
                    def p(i):
                        return (c*comb(i,degree) + b*comb(i,degree-1)
                                + 11*comb(i,degree-2) + 2*i+97)
                    ds = [data([p(stride*i+j) for j in range(5)])[1][0]
                          for i in range(order+2)]
                    for _ in range(order-1):
                        ds = [y-x for x,y in zip(ds,ds[1:])]
                    top = ds[1]-ds[0]
                    self.assertEqual(ds[2]-ds[1],top)
                    self.assertEqual(top*factorial(degree)**3,
                                     -2*degree**2*(degree-1)*factorial(order)*c**3*stride**order)
                    self.assertEqual(2*c*stride*ds[0],
                                     top*(2*b+c*(5-degree+(order-1)*stride)))
