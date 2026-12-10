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
313, and directly covers 25 through 3786 to handle the small
cases where the prime product does not yet dominate the
table. Consequently every n>24 with `313# ∤ n` is covered,
where 313# is the product of the primes through 313. This
proves the full target below 313# and covers infinitely many
arguments above it.

The larger table check uses an odd-only Eratosthenes sieve.
Build and run it from the repository root:

```sh
g++ -O3 problems/a394500/check_residue_cover.cpp -o /tmp/a394500-cover
/tmp/a394500-cover
```

It checked 302 prime bases from 317 through 2477. The largest
least representative was 1,968,310,319. For these bases, the
earlier prime product is at least 37#, which exceeds the
entire sieve bound plus the largest square modulus. Combined
with the Python check, this covers every n>24 with
`2477# ∤ n`.


## Eventual coverage

Linnik's theorem gives constants C and L such that the least
prime in a reduced class modulo q² is at most `C*q^(2L)`.
The earlier prime product grows exponentially in q by
Chebyshev's bound, so it eventually exceeds
`C*q^(2L)+q²`. This proves that only finitely many q can
require a residue table or a direct check. To finish the
tail via this route, an explicit domination threshold must
meet the verified tables. The current computation leaves
multiples of 2477# below the analytic threshold.
[Maynard, On the existence of products of primes in arithmetic progressions, introduction](https://doi.org/10.1112/blms.12990)

## An explicit upper endpoint for the remaining prime bases

For a prime q≥16500, let m=q² and x=exp(0.89q).
Then `m≥10^5` and `log x≥4 R₁ (log m)²`, with
`R₁=9.645908801`. The latter follows by comparing
`0.89q` with `16 R₁ (log q)²` at 16500 and using the
increase of `q/(log q)²`.

Apply Bennett–Martin–O'Bryant–Rechnitzer Lemma 6.10,
subtracting the proper-power contribution using Lemma
6.11. If there is an exceptional zero modulo m, its
character is induced by the quadratic character modulo
q. Indeed the kernel of reduction modulo q has odd
order q and any real character is trivial on it.
Proposition 1.11 applied at modulus q bounds the zero
by `1−40/(sqrt(q)*(log q)²)`. This conductor bound
matters because using m in that proposition would be
too weak here.

Divide the total error in the estimate for theta by
`x/φ(m)`. Its three terms are bounded respectively by

- `1.012 exp(−35.6 sqrt(q)/(log q)²)`,
- `1.4579 q² sqrt(0.089q) exp(−sqrt(0.089q))`,
- `1.001 q² exp(−0.445q)`.

For the middle term, use `φ(m)<q²` and the decrease of
`t exp(−t)` for t>1. Each displayed bound is below
1/4 at q=16500 and decreases thereafter. Consequently
every reduced residue class modulo q² contains a prime
at most x.
[Bennett et al., Proposition 1.11 and Lemmas 6.10–6.11](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf)

Rosser and Schoenfeld's lower bound
`theta(q−1)>(q−1)(1−1/log(q−1))>0.895q`
shows that the earlier prime product is greater than
`exp(0.895q)>x+q²`. This closes the analytic tail for
q≥16500. The remaining cases have least prime nondivisor
strictly between 2477 and 16500.
[Rosser and Schoenfeld, equation (3.16)](https://doi.org/10.1215/ijm/1255631807)
