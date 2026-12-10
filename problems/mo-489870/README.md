# MO 489870

The argument below targets statement blob `3f650a647cd54b87dc3e6775f0e869d447f4aea5` at upstream `f55e307d0b`. The [complete Lean proof](../../proofs/mo-489870.lean) passed the stock checker and was filed as [receipt 74725](https://lefttosolve.com/r/74725). [MathOverflow question](https://mathoverflow.net/questions/489870)

## Normalization of Dwork’s constant

Write `B_(mp)` for the coefficient of `t^(mp)` in
`exp(πt) exp(-πt^p)`, with `π^(p-1) = -p`. The two exponential
factors contribute degrees `pℓ` and `p(m-ℓ)` for `0 ≤ ℓ ≤ m`.
After dividing by `π^m` their product contributes
`(-1)^m p^ℓ / ((pℓ)! (m-ℓ)!)`. Multiplying by
`(-1)^(m-1) (m-1)!` gives exactly the statement's `dworkTerm p (m-1)`.
The MathOverflow question uses twice the sum of these terms.

Let `Γ_p` denote Morita’s function. Its integer product formula identifies
`gammaAtBlock p l` with `Γ_p(1+pl)`. Thus the checked limit identifies
Dwork’s `γ` with `-2p` times the difference-quotient limit of
`1/Γ_p` at 1 along `1+p^(k+1)`. In derivative notation this is
`γ = -2p (1/Γ_p)'(1) = 2p Γ_p'(1)`, using `Γ_p(1) = -1`.
The Lean statement expresses the identity through the specified sequence
of difference quotients. [MathOverflow normalization](https://mathoverflow.net/questions/489870/a-constant-appearing-in-dworks-work-on-the-bessel-equation?r=31)

## A uniform estimate for the Newton coefficients

Work in the valuation ring of `ℚ_[p]`. Put
`a_j = p^j j! / (pj)!` and `g(j) = (-1)^(j+1) a_j`.
Canceling factors divisible by `p` gives
`a_j = (∏_{b<j} ∏_{1≤r<p} (pb+r))⁻¹`. In particular each `g(j)`
is integral. For odd `p`, `g(j) = (gammaAtBlock p j)⁻¹` at every
integer `j`. For `p = 2` they agree at zero and at `j = 2^k` for
`k ≥ 1`.

Write `Δh(j) = h(j+1) - h(j)`. Then `Δg = h g`, where
`h(j) = -∏_{1≤r<p} (pj+r)⁻¹ - 1`. Wilson's theorem gives
`h(j) ≡ 0 mod p`, also for `p = 2`. For each `i ≥ 1`, expand
`(pj+r)⁻¹ = r⁻¹(1+pj/r)⁻¹` by truncating the geometric series
modulo `p^i`. The coefficient of degree `d` is divisible by `p^d`.
The same divisibility holds after multiplying the expansions, so modulo
`p^i` the product, and hence `h`, is represented by a polynomial of
degree less than `i`. It follows that `Δ^i h(j) ≡ 0 mod p^i` at all
`j`. Together with Wilson this gives the exponent `max(1,i)`
for all `i ≥ 0`.

Induct on `n` to obtain `v_p(Δ^n g(j)) ≥ ⌈n/2⌉` uniformly in `j`.
The case `n = 0` is integrality. Apply the iterated product rule to
`Δ^(n-1)(hg)`. Its term with `i` differences on `h` has valuation
at least `max(1,i) + ⌈(n-1-i)/2⌉ ≥ ⌈n/2⌉`. Integer binomial
coefficients and shifts of the arguments preserve the bound.

## Passing to the limit

For `n ≥ 1`, the alternating signs in the difference sum cancel the
signs in `g(j)), giving `Δ^n g(0) = (-1)^n n · dworkTerm p (n-1)`.
Consequently the terms have valuations at least `⌈n/2⌉ - v_p(n)`,
which tends to infinity. Completeness and the ultrametric inequality
give summability.

For positive integers `l`, finite Newton inversion gives the difference
quotient `(g(l)-g(0))/l` as the sum over `1 ≤ n ≤ l` of
`(Δ^n g(0)/n) binom(l-1,n-1)`. The binomial coefficients are
integers, so the same valuation estimate bounds the tails uniformly
in `l`. For fixed `n` the binomial polynomial at `l-1) tends to
`(-1)^(n-1)` as `l = p^k → 0` p-adically. Deleting a uniformly
small tail and taking the limit in the remaining finite sum gives
`-∑' m, dworkTerm p m`. Division by `p` yields the landed
statement's quotient with denominator `p^(k+1)`.

As a check, modular inversion modulo `p^90` verified the coefficient
bound for all Newton degrees 1 through 160 at `p = 2, 3, 5, 7`.
The bounds were checked on the actual binomial sums in the statement,
including the positive binomial sum at `p = 2`.
