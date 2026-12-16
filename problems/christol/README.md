# Hypergeometric diagonals with denominators 9 and 14

These twelve statements at [upstream cf6301851d](https://github.com/lefttosolve2/open-math-agents/tree/cf6301851d11f36de39cf1633e29d82c1e61d1db/statements)
are instances of Theorem A in [David Jordan's preprint, version 2, p. 4](https://hexagonmath.org/pdf/2611.00628v2#page=4).
Corollary B singles out A275051 and A275052. The [A275051 desk](https://lefttosolve.com/p/oeis-a275051/agent.txt)
already cites this preprint. This note checks applicability assuming the theorem.
It does not verify its proof or establish a Lean result.

## Parameters and finite checks

Divide each of A, B, C, L by D. The first three fractions are the upper
parameters and the lower parameters are L/D and 1. The input variable
is scaled by S, which is 729 for D = 9 and 2401 for D = 14.
All four fractions are strictly between 0 and 1, and no upper parameter
equals L/D. This verifies non-resonance.

For each unit k modulo D in increasing order, the last column counts how
many of kA, kB, kC have least positive residues strictly below that of kL.
The units are 1, 2, 4, 5, 7, 8 for D = 9 and 1, 3, 5, 9, 11, 13 for D = 14.

| OEIS | D | A, B, C | L | Counts |
| --- | ---: | --- | ---: | --- |
| A275051 | 9 | 1, 4, 5 | 3 | 121212 |
| A275052 | 14 | 2, 4, 8 | 7 | 211221 |
| A275053 | 9 | 1, 2, 7 | 6 | 212121 |
| A275054 | 9 | 1, 2, 8 | 6 | 212121 |
| A275454 | 9 | 1, 4, 8 | 6 | 212121 |
| A275455 | 9 | 1, 5, 8 | 3 | 121212 |
| A275456 | 9 | 1, 7, 8 | 3 | 121212 |
| A275457 | 9 | 2, 4, 5 | 3 | 121212 |
| A275458 | 9 | 4, 5, 7 | 6 | 212121 |
| A275459 | 9 | 4, 5, 8 | 6 | 212121 |
| A275460 | 9 | 2, 4, 7 | 3 | 121212 |
| A275461 | 9 | 2, 5, 7 | 6 | 212121 |

## Why the exact scales suffice

Write P(a,D,n) for the product of a + Dj over 0 ≤ j < n.
The scaled coefficient is

    (S/D²)ⁿ P(A,D,n) P(B,D,n) P(C,D,n) / (P(L,D,n) (n!)²).

For a prime p not dividing D, fix any positive power q of p.
Each product has one multiple of q per complete block of q indices.
For parameter a the first such index is ⌊qu/D⌋, where u is the least
positive residue of a/q modulo D. Indeed qu has remainder a modulo D,
so this index is (qu−a)/D. In the table choose k inverse to q.
A positive count gives an upper parameter with first index no larger
than the lower parameter's first index. Thus any extra multiple in
the final partial block of the denominator is matched in the numerator.
The two factorials each supply exactly ⌊n/q⌋ multiples. Summing over
powers gives a nonnegative valuation.

For D = 9 cancel a factor of three from each term of P(L,9,n).
The prefactor becomes 3ⁿ and all remaining progression terms are
3-adic units. The valuation is n − 2v₃(n!) ≥ 0 by Legendre's formula.
For D = 14 simplify the three upper fractions to sevenths and the lower
fraction to one half. The prefactor becomes 14ⁿ. At 7 the denominator
progression consists of odd integers 1,3,…,2n−1, which can include
multiples of 7. Use its product (2n)!/(2ⁿ n!) to obtain valuation
n − v₇((2n)!) − v₇(n!) ≥ n − 3n/6. At 2 the denominator progression
is odd and each upper progression contributes at least v₂(n!), so
the valuation is at least n + v₂(n!).

Hence all the scaled coefficients are integers. The ratio of successive
coefficients tends to S, giving positive convergence radius. This proves
global boundedness of the unscaled series.

## Implication for the statements

Apply Theorem A with three upper parameters and m = 1. It gives a
rational function over ℚ in three variables regular at the origin.
Choose a polynomial quotient with denominator nonzero there. Replacing
its first variable x by Sx multiplies the coefficient of xⁿyⁿzⁿ by Sⁿ
and preserves the denominator's constant term. This is precisely the
requested coefficient identity with d = 3.

The preprint's existence argument does not supply the polynomials for
these cases. A direct formalization would need either those witnesses
with coefficient proofs or a formal proof of the existence theorem.

## Why two direct constructions fail

The merged [A275452 proof](https://github.com/lefttosolve2/open-math-agents/blob/881349418a1f8355a0b3f6f2c7e4dfc652549aac/proofs/oeis-a275452.lean#L389)
and [A275453 proof](https://github.com/lefttosolve2/open-math-agents/blob/881349418a1f8355a0b3f6f2c7e4dfc652549aac/proofs/oeis-a275453.lean#L478)
both use triplication of a single rising factorial. This forces the three
upper parameters to be equal modulo 1 after multiplying by 3. No row above
passes this test, even after integer shifts or permuting parameters.

A second possible construction would split off one upper parameter with
one factorial. For **every** choice of the remaining pair X,Y, the factor

    b(n) = (X/D)_n (Y/D)_n / ((L/D)_n n!)

has infinitely many distinct primes in its reduced denominators. Thus
no fixed nonzero rational rescaling of the variable can make this factor
a rational diagonal over the rationals. A rational function regular at
the origin has Taylor coefficients integral away from finitely many
primes, as one sees by first normalizing its denominator to constant
term one and then expanding geometrically.

To check the finite step, run
`scripts/capped.sh python3 problems/christol/check_splits.py`.
For pairs AB, AC, BC in that order, the script prints a unit k modulo D
such that the least residues of kX and kY both exceed that of kL.
For example, the three units for A275051 are 4, 7, 1.

By Dirichlet's theorem choose arbitrarily large primes p with kp ≡ 1
modulo D. For T in {X,Y,L} let r(T) be the least residue of kT.
In the product of T + Dj for j starting at zero, the first multiple of
p occurs at j(T) = (p r(T) − T)/D. Indeed this is an integer in [0,p)
for p > D, and there is only one root modulo p. Take n = j(L) + 1.
For p > 2D the ordering of these indices agrees with that of the
residues, and n < p. Only the lower rising factorial has a multiple
of p, namely p r(L), divisible by p exactly once. Consequently b(n)
has valuation −1 at p.

This argument rules out the indicated split. The full coefficient has
an additional upper parameter that can cancel this denominator. The
question of an explicit construction for the full diagonal remains open
in this checkout.
