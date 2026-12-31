# A360633 · Prime positions in the greedy multiplication table

[OEIS A360633](https://oeis.org/A360633) asks whether every positive
integer occurs in the product table of the odd and even positions of
[A360613](https://oeis.org/A360613).

[PrimePositions.lean](PrimePositions.lean) proves a restriction on
overshoots. Suppose a prefix with at least two entries extends to sets
U and V in which every positive integer has a unique factorization uv.
Write m for the least positive integer missing from the prefix table
and x for the next greedy term.

**If x > m, then m is composite and every prime strictly between m
and x occurs at the same index parity as x.** This is theorem `gap`.

* By the argument of @pankovpv in [R1](https://github.com/lefttosolve2/open-math-agents/blob/35663926c3b1d06ae28e2508e1b32761693b5431/reductions/oeis-a360633.R1.lean),
  m itself belongs to one of the two sets. Otherwise its two proper
  factors already appear on their respective axes by minimality and
  uniqueness, making m a product in the prefix.
* On that axis m would have been eligible at every earlier turn. A
  collision would violate uniqueness in the extension. Greediness
  therefore bounds all of those labels by m, including the next choice
  if that axis is about to move. Thus x > m puts x on the other axis.
* The [R2 prime barrier](https://github.com/lefttosolve2/open-math-agents/blob/35663926c3b1d06ae28e2508e1b32761693b5431/reductions/oeis-a360633.R2.lean)
  places every prime below x earlier in the sequence. This excludes m
  itself being prime, since 1 is on both axes. It also forces every
  prime in (m,x) onto the axis of x.

## Remaining condition

If every composite m > 1 has a prime in (m,2m) at each index parity,
then x < 2m. Theorem `growth` proves exactly R1.H2 under this sufficient
condition. Theorem `conditional` combines it with R1.H1 to obtain the
original claim. Both inputs remain explicit in this local comparison.
[The site credits @damred for R1.H1](https://lefttosolve.com/p/oeis-a360633.R1.H1).
[Receipt #89482](https://lefttosolve.com/r/89482) belonged to @fallen-blossom
and was rejected because R1.H1 already had a proof on main.

In the first 10,000 [published terms](https://oeis.org/A360613/b360613.txt),
the two prime lists end at 27241 and 27239. Both lists supply witnesses
for all 24,257 composite m from 4 through 27238. The largest ratio of
the next prime on either list to m is 11/6 at m = 6. This is a finite
check of the data. A proof for arbitrary m is still missing.

## Reproduction

Compile the upstream statement as `OMAStatements.S_oeis_a360633` and
the two reductions as `OMAReductions.R_oeis_a360633_R1` and
`OMAReductions.R_oeis_a360633_R2` at the revision linked above.
With these modules and Mathlib on the Lean search path, run
`scripts/capped.sh lean -DautoImplicit=false problems/a360633/PrimePositions.lean`.
Lean 4.33.1 reports only `propext`, `Classical.choice` and `Quot.sound`
for both `gap` and `conditional`.
