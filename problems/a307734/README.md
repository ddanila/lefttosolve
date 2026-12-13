# A307734 — how long can a factorial retain two entries?

[OEIS A307734](https://oeis.org/A307734) asks whether infinitely many
adjusted frequency depths occur among factorials. The [reduction](../../reductions/oeis-a307734.R1.lean)
uses the exponent multiset proposed by @zhoubobby on the problem desk on
2026-12-05. Replace each distinct entry by its multiplicity at each round.

## Checked stopping law

The [H1 proof](../../proofs/oeis-a307734.R1.H1.lean) works for every integer
$m>1$. Let $w_j$ count entries after $j$ rounds. The next profile sums to
$w_j$ and has $w_{j+2}$ distinct positive values. Thus

$$w_{j+2}(w_{j+2}+1) \le 2w_j.$$

At its minimum the width must therefore be one. By unique factorization,
the [prime transformation](https://oeis.org/A181819) produces a prime
exactly when the current width is one. Allowing for an initially prime
input, the depth $n$ always exists and $w_j>1$ exactly when $j+2<n$.

For example, $5!=2^3 3^1 5^1$ gives profiles $(3,1,1),(2,1),(1,1),(2),(1)$
and depth 5. A scan through 999 reproduced the first factorial indices
1, 2, 3, 4, 5, 7, 26, 65 and 942 for depths 0, 1 and 3 through 9.

## Open H2

For each round $j$, find a factorial whose profile still has two or more
entries. The triangular inequality bounds the duration from above. A lower
bound needs control over repetitions among the multiplicities themselves.
