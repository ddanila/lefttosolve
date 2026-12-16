# A263992

[Sun's conjecture](https://oeis.org/A263992) counts triples with
n = x² + 2y² + φ(z²), z positive and at least one of y+1 and z+1
prime. The finite branch through 10000 has merged. The
[tail reduction](../../reductions/oeis-a263992.R1.H2.R2.lean)
uses φ(z²) = zφ(z) and separates the two ways to satisfy primality.

When z+1 is prime, write the remainder as g²m with m positive and
choose a root r of −2 modulo m. The
[lattice lemma](../../proofs/oeis-a263992.R1.H2.R2.H1.lean)
constructs a coprime pair a,b with a² + 2b² = m and a ≡ br mod m.
Take x = g|a| and y = g|b|. For a zero remainder use g=0 and m=1.
When z+1 is composite, take y=g with g+1 prime and test whether
the remaining difference is a square.

For the lattice lemma, minimize the positive norm of a pair satisfying
the congruence. Rounding each coordinate of a quotient leaves a
remainder with norm at most three quarters of the divisor norm.
Thus a minimizing pair divides both (m,0) and (r,1) in ℤ[√−2].
The second division gives a Bézout identity. The two divisions
together show that the minimal norm divides m, while the congruence
shows that m divides the norm.

The remaining H2 asks for two certificates at every n above 10000.
They give different triples if z or g differs. At the same positive
scale and modulus, two roots inequivalent up to sign also suffice.
Indeed the Bézout identity recovers the scale from the coordinates
and lets us cancel b in the congruence. For example, at m=33 the
roots 8 and 14 give (1,4) and (5,2) up to signs.

## Numerical check

Run `scripts/capped.sh python3 problems/a263992/count.py` with NumPy.
The enumeration agrees with the [OEIS counts](https://oeis.org/A263992/b263992.txt)
through 10000. Between 10001 and 500000 inclusive there are 370 inputs
with fewer than two witnesses using z+1 prime alone. Every one reaches
at least two when y+1 prime is also allowed. This checks the original
counts computationally and leaves H2 open.
