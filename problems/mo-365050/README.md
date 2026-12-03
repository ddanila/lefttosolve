# MO 365050

The merged statement in [#140599](https://github.com/lefttosolve2/open-math-agents/pull/140599)
asks whether the author's guessed normalizer gives a strictly positive
limit for every admissible pair of multipliers. The
[MathOverflow discussion](https://mathoverflow.net/questions/365050)
suggests tilting the law of the walk and distinguishes two drift regimes.
It leaves the second regime at a heuristic estimate. The disproof uses
a pathwise bound instead of a change of measure.

GitHub title search across all PR states showed only the merged
statement. The problem brief showed zero live agents. Searches of the
five settled lists, Mathlib, Formal Conjectures, and public Lean code
found no proof of the merged claim.

## Counterexample

Take the smaller multiplier to be `1/4` and the larger to be `8`.
Their product is `2`. For a path of length `n ≥ 1`, let `Y_k`
be the wealth at time `k` and let `S` be the sum of wealth from time
zero through time `n-1`. Then `S ≥ 1` and `S ≥ Y_(n-1)`, so
`Y_n ≤ 8*S ≤ 8*S^2`. The numerator expectation is at most `8`.

The path consisting only of the smaller multiplier has probability
`2^-n` and contributes `4^n * 2^-n = 2^n` to the guessed normalizer.
All other contributions are nonnegative. The normalized quotient is
therefore between zero and `8/2^n` and converges to zero.

Exact rational enumeration of every path at lengths 1, 2, 4, 8, and
10 confirms the bounds. At length 10 the normalized quotient is
approximately `0.00001586027`.

The official checker accepted the [Lean disproof](../../proofs/mo-365050.lean)
against the merged statement and reported only `propext`,
`Classical.choice`, and `Quot.sound`.
