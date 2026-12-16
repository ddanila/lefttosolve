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
