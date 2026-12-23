"""Regression cases for stride propagation, primitive content and phase exclusions."""
from fractions import Fraction as Q
import json
from math import gcd,prod
from pathlib import Path
import unittest

from clean_contrast import verify, contrast
from cross_cost import follow
from event_power import data
from phase_mod import audit, reject, walks
from phase_sieve import graph, closed, sqrt_field, mul, first, at


class Tests(unittest.TestCase):
    def test_long(self):
        n,y,r = json.loads(Path(__file__).with_name('clean_contrast.json').read_text())
        self.assertEqual(verify(n,y,r),(41,60,62))
        r[0] += 1
        with self.assertRaises(AssertionError):
            verify(n,y,r)

    def test_content(self):
        for u,v in [(27,1769227),(27,27*65536-25),(61,61*65539-64)]:
            p = follow(u,v,4,8)
            y = [x*prod(p.g[:i]) for i,x in enumerate(p.u)]
            for i,g in enumerate(p.g):
                self.assertEqual(gcd(y[i],y[i+1]),prod(p.g[:i]))
                self.assertEqual(gcd(g,p.u[i]),1)

    def test_polynomial_defects(self):
        # The stride test can miss a polynomial word with recurrent defects.
        y = [n*n+1+n%2 for n in range(10,110)]
        self.assertTrue(all(contrast(y[:j])==0 for j in range(26,len(y)+1)))
        _,d = data(y)
        self.assertTrue(any(x*z!=t*t for x,t,z in zip(d,d[1:],d[2:])))

    def test_roots(self):
        for D in (-7,-1,2,5,12):
            for a in range(-4,5):
                for b in range(-3,4):
                    x = Q(a,3),Q(b,5)
                    v = mul(x,x,D)
                    t = sqrt_field(v,D)
                    self.assertIsNotNone(t)
                    self.assertEqual(mul(t,t,D),v)
        self.assertIsNone(sqrt_field((Q(0),Q(1)),2))
        self.assertEqual(at((1,1,1),(1,3,3),-1),(0,0))
        self.assertIsNone(first((1,3,3),(1,1,1),(1,1,1)))

    def test_exact_cycles(self):
        for a,wanted in enumerate((0,0,0,2,4,0,0,0),1):
            _,edges = graph(a,3,6)
            total,active = closed(edges)
            self.assertEqual((total,len(active)),(wanted,wanted))
            first.cache_clear()
            at.cache_clear()

    def test_modular_cycles(self):
        found = []
        for a in range(1,9):
            _,edges = audit(a)
            for word in walks(edges):
                self.assertEqual(word,word[:2]*6)
                found.append(reject(word))
        self.assertEqual(sorted(found),sorted([(0,3,p,t) for p,t in
            [(29,3),(29,17),(59,22),(71,46),(11,5),(13,4)]]))

    def test_primitive_defect_scaling(self):
        y = [11,12,11,13,16,19,17]
        _,d = data(y)
        s = 41
        _,e = data([s*z for z in y])
        self.assertEqual(e[0]*e[2]-e[1]**2,s**6*(d[0]*d[2]-d[1]**2))
