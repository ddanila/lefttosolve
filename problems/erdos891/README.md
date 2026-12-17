# Erdős 891 exceptional windows

Fix a prime P and let M be the product of the k primes up to P.
A window of length M contains one multiple of M. If the window
has no number with more than k distinct prime factors, that
multiple has exactly the first k primes as its support.

[WindowBound.lean](WindowBound.lean) checks that the number of
failing positive starts below X is at most
M · 2^k · floor(sqrt(X+M)). Each failure is the difference
between a smooth number at most X+M and an offset below M.
Mathlib bounds the number of those smooth numbers, and each
one gives at most M possible starts. Instantiate the Lean
cutoff K at P+1 to match the merged H2 leaf.

For fixed P this proves the required window property for a
density-one set of starts. The full leaf asks for every
sufficiently large start, so the exceptional starts remain
to be addressed.

## Erdős 891, six consecutive integers

The [reduction by @bdharris26](https://github.com/lefttosolve2/open-math-agents/blob/0e97acb499ad3e2a081808ed1810d8f00329b923/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H2.R1.lean)
asks for a member with three distinct prime factors in each of three windows
starting at M − i for i in {3, 4, 5}, where M = 2ᵃ3ᵇ. H1 treats the boundary
exponents and H2 treats restricted interior pairs.

### Why a fixed list of witness primes cannot suffice

Fix any finite set P of primes. Let L run through positive multiples of
twice the product of p − 1 over p in P greater than 3. Use any of these pairs.

| Case | a | b |
| --- | --- | --- |
| H1 | 1 | 1 + L |
| H1 | 1 + L | 1 |
| H2 | 1 + L | 1 + 2L |

All exponents are odd. In the last row, gcd(L, 1 + 2L) = 1,
gcd(1 + L, 2L) = 1 since L is even, and gcd(1 + L, 1 + 2L) = 1.
Thus even the restriction excluding a common composite divisor holds.

For p in P above 3, Fermat's little theorem gives M ≡ 6 modulo p.
This also holds for p = 2 and p = 3 since both divide M. So for every
offset j from −5 through 2, the primes in P dividing M + j are exactly
those dividing 6 + j. These reference values run from 1 through 8.
Only 6 has two distinct prime factors, and it corresponds to M itself,
whose only prime factors are always 2 and 3.

Consequently any successful witness in any of the three windows must
have **at least two distinct prime factors outside P** along these
arbitrarily large inputs. This rules out certifying all three factors
by a finite residue table. It also rules out combining two table
factors with a single additional prime obtained by growth. The argument
does not rule out methods that produce two varying primes or prove
that a particular cofactor cannot be a prime power.

## Boundary cases with composite exponents

[Rays.lean](Rays.lean) proves that H1 is equivalent to its restriction to
prime exponents. It uses a local copy of the exact H1 statement from the
[merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/0e97acb499ad3e2a081808ed1810d8f00329b923/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H2.R1.lean).
The proof adapts @bdharris26's fresh-prime argument to odd powers of 3.

Write M = c xⁿ for (x,c) equal to (2,3) or (3,2). If n = de is odd
and d,e ≥ 2, all three windows contain M − c = c(xⁿ − 1). The first
power gives a prime p dividing xᵈ − 1 but not x − 1. The next gives a
prime q dividing xⁿ − 1 but not xᵈ − 1. Neither equals c. For x = 2,
odd powers are 2 modulo 3. For x = 3, the old factor 2 already divides
both x − 1 and xᵈ − 1. Thus c, p and q are three distinct prime divisors.

The fresh prime exists because uʳ − 1 exceeds r(u − 1). At an old odd
prime, lifting the exponent gives the same valuation on both sides.
At 2, the bases in use are even or 3 modulo 4, and r is odd, so the
valuation cannot increase either.

Checked with Lean 4.33.1 using `scripts/capped.sh lake env lean -j2 -DautoImplicit=false problems/erdos891/Rays.lean`
in the matching mathlib environment. The theorem `Erdos891Rays.boundary_iff`
uses propext, Classical.choice and Quot.sound. For prime n the factorization
n = de is unavailable. Neither prime family is settled by this argument.
