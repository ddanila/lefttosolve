"""Exact arithmetic for the 3/5 cutoff in README.md."""
from fractions import Fraction
from math import gcd

divisors = [d for d in range(1, 211) if 210 % d == 0]
mu = {d: (-1)**sum(d % p == 0 for p in (2, 3, 5, 7)) for d in divisors}
A = sum(Fraction(mu[d], d*d) for d in divisors)
assert A < Fraction(627, 1000)
for t in range(210):
    B = sum(Fraction(mu[d]*(d-2*(t % d)), d*d) for d in divisors)
    C = sum(Fraction(mu[d]*(t % d)*((t % d)-d), d*d) for d in divisors)
    assert B <= Fraction(7, 6) and C <= 2

def margin(e):
    return 13*e*e - 1034*e - 3000

assert margin(100) > 0 and 26*100 > 1034
total = 0
for e in range(1, 100):
    total += 2*sum(gcd(i, e) == 1 for i in range(1, e+1))
    r = (4*e+2)//5
    if e >= 24:
        assert 15*total + 10*e < r*(24*e+15-15*r)
print("Verified 210 residues and exponents 24 through 99.")
