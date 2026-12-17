# A321576 for composite numbers with a small prime factor

[SmallFactor.lean](SmallFactor.lean) proves the [A321576 conjecture](https://oeis.org/A321576)
whenever n is composite and its least prime factor p is less than 89.
There is no upper bound on n in these cases. The result uses the divisor
lifting idea from [R1](https://github.com/lefttosolve2/open-math-agents/blob/a5403b512b2c2726da506a26664336200d3619ac/reductions/oeis-a321576.R1.lean)
and the two-prime approach credited to @gblacher2 in [R3](https://github.com/lefttosolve2/open-math-agents/blob/a5403b512b2c2726da506a26664336200d3619ac/reductions/oeis-a321576.R3.lean).

Suppose all divisors of 2ⁿ − 1 are 1 modulo n. Write n = pk. For
each p choose a divisor d of 2ᵖ − 1. Then n divides d − 1, so k
divides (d − 1)/p. Because k > 1, a prime q dividing k must occur in
the certified factorization of (d − 1)/p. Also q ≥ p by minimality.

For each remaining q it suffices to find a divisor of 2ᑫ − 1 that
is not 1 modulo p. Usually we can take 2ᑫ − 1 itself. For example
at p = 17, d = 131071 leaves q = 257. The divisor 535006138814359
of 2²⁵⁷ − 1 has residue 2 modulo 17. The q = 331 witness is also
listed in [DERIVE Newsletter 48, page 46](https://www.austromath.at/dug/dnl36_52/dnl48.pdf#page=46).
Lean checks every factorization and witness directly.

The theorem `obstruction` shows any counterexample has p ≥ 89 and
n ≥ 7921. For every a dividing n, every divisor greater than 1 of
2ᵃ − 1 must exceed p². Neither restriction deals with arbitrarily
large least factors. The merged reductions still require those cases.

With the matching Lean 4.33.1 mathlib environment, run
`scripts/capped.sh lean -j2 -DautoImplicit=false problems/a321576/SmallFactor.lean`.
The axiom audits for `small_factor` and `obstruction` report only
propext, Classical.choice and Quot.sound.
