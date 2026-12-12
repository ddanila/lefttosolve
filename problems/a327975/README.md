# A327975 · First exits in the arithmetic derivative tree

[OEIS A327975](https://oeis.org/A327975) asks whether an infinite simple path
starts at 5 when each child has arithmetic derivative D equal to its parent.

The [reduction](../../reductions/oeis-a327975.R1.lean) and
[sharp bound](../../proofs/oeis-a327975.R1.H1.lean) give an equivalent test.
For each B ≥ 5, look for an integer m satisfying all three conditions.

1. B < m ≤ ⌊B²/4⌋.
2. No prime p ≤ m has pᵖ dividing m.
3. Starting at m, reach 5 in at most B+1 derivatives, staying at or below B
   after the first step through the visit to 5.

For example, B = 5 forces m = 6. At B = 14 both 33 and 49 work.
The path 49 → 14 → 9 → 6 → 5 attains the upper bound.

## Why these bounds suffice

For a composite m choose a prime p dividing m and a prime q dividing m/p.
The derivative includes contributions of at least m/p and m/q ≥ p.
When p = q the exponent is at least two, so both contributions still count.
Thus D(m) ≥ m/p + p and D(m)² ≥ 4m. Equality holds for every prime square.

If pᵖ divides m, it divides each summand of D(m). Only the term for p can
lose a factor p from division. If the exponent is exactly p, its coefficient
restores that factor. Higher exponents leave enough factors after division.
Iteration preserves divisibility, which rules out reaching 5.

On an infinite injective path, the first exit above B occurs by index B+1
by counting. Conversely, bounded depth allows only bounded values by the
inverse bound. Exits above every B therefore imply arbitrarily long paths.
Finite branching then produces an infinite path, adapting our
[A189760 argument](../a189760/README.md) and desk note #837769.

The official checker accepted both files with the parent staged for H1.
**H2 remains open.** Each B gives a finite search. Proving success for all
B would resolve both this question and the depth question in A189760.
