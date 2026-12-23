"""Finite exact audits for the denominator identities and quiet interval argument."""
import unittest
from math import prod
from cross_cost import Path, follow, scan
from quotient_audit import heights, saturation, survivors
from event_power import data


def contrast(xs):
    return xs[25]-xs[24]-2*(xs[13]-xs[12])+xs[1]-xs[0]


class Origin(unittest.TestCase):
    def test_scan(self):
        counts,p = scan()
        self.assertEqual([counts['depth',i] for i in range(1,6)],[5032,1095,98,6,0])
        self.assertEqual((counts['higher'],counts['lower'],counts['hidden']),(1740,12,507))
        self.assertEqual((counts['nonzero'],counts['clean nonzero']),(6,2))
        self.assertEqual(p,follow(27,1769227,4,8))
        self.assertEqual(p.g,(1,1,1,4))

    def test_intervals(self):
        p = follow(27,1769227,4,8)
        for i in range(5):
            self.assertEqual(p.audit(i,i),(1,1,1,1))
            for j in range(i+1,5):
                c,_,g,r = p.audit(i,j)
                if j==i+1:
                    self.assertEqual((c,r),(p.g[i],1))
                if g==1:
                    self.assertEqual((p.v[j]*p.u[i]-p.v[i]*p.u[j])%p.v[i]**2,0)
        windows = [(0,3),(1,4),(2,4),(2,4)]
        W = max(sum(i<=k<j for i,j in windows) for k in range(4))
        self.assertEqual(prod(p.g)**W % prod(p.audit(i,j)[0] for i,j in windows),0)

    def test_hidden(self):
        # 5/12 - 1/4 - 1/8 = 1/24. Cancellation on both steps.
        p = Path((5,1,1),(12,6,24),(4,8),(8,2))
        self.assertEqual(p.audit(0,2),(4,1,16,4))
        self.assertEqual(p.audit(0,1)[0],8)
        self.assertEqual(p.audit(1,2)[0],2)

    def test_quiet(self):
        for s,a in [(1,k) for k in range(-2,3)]+[(-1,0)]:
            x = [100000,100003,100011]
            for _ in range(60):
                x.append(s*x[-3]+(-s-a)*x[-2]+(a+1)*x[-1])
            _,ds = data(x)
            self.assertTrue(all(y==s*z for z,y in zip(ds,ds[1:])))
            self.assertTrue(all(contrast(x[i:])==0 for i in range(len(x)-25)))
            # Model the transport congruence without assuming these are exact seed paths.
            p = 1000000007
            t = [x[0]+p]
            for z,y in zip(x,x[1:]):
                t.append(t[-1]*(y*pow(z,-1,p)%p)%p)
            self.assertEqual(contrast(t)%p,0)
            t[25] += 1
            self.assertEqual(contrast(t)%p,1)

    def test_falling_coefficients(self):
        # Independent leading term via a Vandermonde determinant on monomials.
        from math import comb, factorial
        for d in range(3,41):
            xs = [d,d-1,d-2]
            leading = prod(xs[j]-xs[i] for j in range(3) for i in range(j))*d*d*(d-1)
            self.assertEqual(leading,-2*d*d*(d-1))
            n = 3*d-6
            points = [data([(j+k)**d for k in range(5)])[1][0] for j in range(n+1)]
            coefficient = sum((-1)**(n-j)*comb(n,j)*v for j,v in enumerate(points))
            self.assertEqual(coefficient,leading*factorial(n))

    def test_local(self):
        self.assertEqual(len(heights()),7)
        self.assertEqual(saturation(),{2:11,3:17,5:17,7:5,11:43,13:31,29:61,31:83})

    def test_full_vector(self):
        self.assertEqual(survivors(-1),[3,3603597,3603603,14414397,14414403,18017997])
        self.assertEqual(survivors(1),[0,2,3,3603598,7207198,10810802,14414402,18017997,18017998])
