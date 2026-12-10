# A394500 prime plus nonsquarefree number

The tail in R1.H2.R1.H2.R1.H4 asks for each n>15000 to be
written as p+k with p prime and k positive and nonsquarefree.
The three finite sibling bands have open PRs 246770, 246772
and 246775 as of the December 10 check.

## Residue cover

Let q be the least prime that does not divide n. Then n is
at least the product of all primes smaller than q, and its
residue modulo q² is coprime to q². For each such residue,
take a prime representative p. If the largest representative
in the table plus q² is at most the earlier prime product,
then p≤n−q² for every n in this case. Since q² divides n−p,
this produces the desired witness.

Run `python3 problems/a394500/check_residue_cover.py`. It
checks all reduced residue classes for every prime q through
199, and directly covers 25 through 3786 to handle the small
cases where the prime product does not yet dominate the
table. Consequently every n>24 with `199# ∤ n` is covered,
where 199# is the product of the primes through 199. This
proves the full target below 199# and covers infinitely many
arguments above it.

## Eventual coverage

Linnik's theorem gives constants C and L such that the least
prime in a reduced class modulo q² is at most `C*q^(2L)`.
The earlier prime product grows exponentially in q by
Chebyshev's bound, so it eventually exceeds
`C*q^(2L)+q²`. This proves that only finitely many q can
require a residue table or a direct check. To finish the
tail via this route, an explicit domination threshold must
meet the verified tables. The current computation leaves
multiples of 199# below the unquantified analytic threshold.
[Maynard, On the existence of products of primes in arithmetic progressions, introduction](https://doi.org/10.1112/blms.12990)
