# A282226

[Sun's conjecture](https://oeis.org/A282226) asks whether every positive
integer occurs as the number of constrained four-square representations.

[Growth.lean](Growth.lean) proves that the counts are unbounded even
when the represented number is a square. For each positive n, put
t = 2n + 1 and d = t² + 1. Multiply every coordinate of every
representation of n² by d². Both square conditions survive, the order
of the final pair survives, and distinct tuples stay distinct.

For the new target (nd²)², take x = y = 0 and use the Pythagorean pair
z = 2tnd and w = (t² − 1)nd. Since t ≥ 3 we have z ≤ w.
Since 2tn < d we have 0 < z < d², so this tuple is outside the image.
Thus r((nd²)²) > r(n²). Iteration proves unboundedness. The increases
can skip values, so exact coverage remains open.

The [checked count 101](../../proofs/oeis-a282226.R1.H2.R1.H1.lean)
uses m = 12586 from the [witness table](https://oeis.org/A282226/b282226.txt).
It adapts the accepted finite counting argument by @walterreade and
depends on [PR #290792](https://github.com/lefttosolve2/open-math-agents/pull/290792).

Growth was checked separately with Lean 4.33.1 against the definition
of r in statement blob f7cc61d237d281aa557ff4249bca2ecb36bae8cc,
omitting the conjecture. With OMAStatements.S_oeis_a282226 built and
on LEAN_PATH, run `scripts/capped.sh lean -j1 -DautoImplicit=false problems/a282226/Growth.lean`.
The axiom report lists propext, Classical.choice and Quot.sound.

## Exact scaling

[Exact.lean](Exact.lean) proves **r(16m) = r(m)**. In a representation
of 16m, the squares modulo 8 force all four coordinates to be even.
The first coordinate x is an even square, so x/2 is still even.
After halving, the sum of squares is 4m. The number of odd coordinates
must be zero or four, and the even first coordinate rules out four.
Thus every coordinate was divisible by four. Dividing by four preserves
both square conditions because 4u is a square exactly when u is.
Multiplication by four on tuples gives the inverse.

Consequently any positive witness yields arbitrarily large ones. For
each count above one, existence is equivalent to existence at a positive
input indivisible by 16. In particular, the count 101 recurs at
12586 · 16^j for every natural j. This symmetry does not produce new
counts. The growth construction also fails to interpolate on its own.
At n = 1 it goes from r(1) = 2 to r(10000) = 14 by direct enumeration.

Build Growth.lean as Growth.olean on LEAN_PATH first, then run
`scripts/capped.sh lean -j1 -DautoImplicit=false problems/a282226/Exact.lean`.
The axiom reports for exact_scale, tail_iff and arbitrarily_large contain
only propext, Classical.choice and Quot.sound.
