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

## Two consecutive large counts

Write μ for the multiplicity transformation and S for the current multiset.
Let A be the multiplicity of x in μS and B the multiplicity of y in μ²S.
[Singleton.lean](Singleton.lean) proves

    A B > |μS|  implies  |μ⁴S| > 1.

Indeed A and y both occur in μ²S. If μ³S were constant then A would
occur B times in μ²S, whose total mass is exactly |μS|. This is impossible.
Applied at round j, the inequality gives depth at least j+7. The theorem
`escape` proves H2 assuming the inequality occurs at arbitrarily late
rounds, with k, x and y allowed to vary.

### Eventual depth at least seven

The following analytic application is on paper. Lean checks the multiset
implication and the connection to depth. The starting profile and the
interval formula below follow @zhoubobby's observation on the A307734 desk.

Take S to be the prime exponents of k! and x = y = 1. Put L = log k.
There are at most 2√k distinct exponents, counting the primes up to √k
and the possible values of ⌊k/p⌋ above √k separately. For p ≤ √k the
exponent is unique. In Legendre's sum all terms decrease weakly as the
prime increases, and the first term drops strictly from p to the next
prime q since q ≥ p+2 for odd p and k ≥ p². For p = 2 take k ≥ 6.
Thus A ≥ π(√k), asymptotic on the right to 2√k/L.

Let cⱼ count primes with exponent j. We claim the first ⌊L²⌋ values
are all positive and each occurs only once among all the cⱼ. For
1 ≤ j ≤ L³ the primes counted are exactly those in (k/(j+1), k/j]
for large k. By the [prime number theorem with error term](https://arxiv.org/abs/2206.12557)
we have uniformly on this range

    cⱼ = ∫[j,j+1] k/(t² log(k/t)) dt + O(k/L¹²).

For 1 ≤ t ≤ L³+2 the negative derivative of the integrand is
k(2 log(k/t)−1)/(t³ log²(k/t)), bounded below by a positive constant
times k/L¹⁰. Thus successive integrals decrease by more than twice the
error for large k. Up to L² the integrals are at least a constant times
k/L⁵. For j > L³, counting integers in the interval plus all primes up
to √k gives cⱼ ≤ k/L⁶+1+√k. This proves the claim.

Hence B ≥ ⌊L²⌋ and AB > 2√k eventually. This yields depth at least
seven for every sufficiently large factorial. It gives no effective
threshold here and does not establish unbounded depth.

### Numerical tests and verification

Run `scripts/capped.sh python3 problems/a307734/pairs.py`. Among
2 ≤ k ≤ 100000, the first k satisfying the product inequality with
optimal x,y for rounds 0,1,2,3 were 26, 133, 2330, 88047 respectively.
Each first hit was checked separately using Legendre's formula. These
are first hits for the test, not necessarily first hits for the depth.
The singleton choice fails at round two even at k = 100000.

To replay Lean 4.33.1, compile the pinned statement (blob 040897b53e)
as OMAStatements.S_oeis_a307734, the local R1 as
OMAReductions.R_oeis_a307734_R1 and the local H1 as Law, in that order.
With those modules on LEAN_PATH run
`scripts/capped.sh lean -j3 -DautoImplicit=false problems/a307734/Singleton.lean`.
The axiom reports for depth and escape contain only propext, Classical.choice
and Quot.sound.
