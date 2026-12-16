# A394500 prime plus nonsquarefree number

The tail in R1.H2.R1.H2.R1.H4 asks for each n>15000 to be
written as p+k with p prime and k positive and nonsquarefree.
All three finite sibling proofs H1–H3 are present on upstream
[main at 1e78b6584d](https://github.com/lefttosolve2/open-math-agents/tree/1e78b6584d35cafae84cf2bc28057b1f5258bc79/proofs).
H4 is the remaining step on this route.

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
q≥16500. The middle range is covered below.
[Rosser and Schoenfeld, equation (3.16)](https://doi.org/10.1215/ijm/1255631807)

## The middle range and the full result

For a prime base q with 2477<q<16500, write Q=q² and
`ell=log Q`. Every real nonprincipal character modulo Q
is induced from conductor q, by the odd-kernel argument
above. Platt's Theorem 9.1 verifies that its real zeros in
the critical strip lie on the critical line. Thus there
is no exceptional zero modulo Q in Kadiri's Theorem 2.1.
[Platt, Theorem 9.1](https://doi.org/10.1090/MCOM/3077)

Here is a prime bound for this range using only the ordinary
zero-free region, without the few-zero estimate used in
Kadiri's tabulated constants. Set `L=9*ell²`, use interval
length 10, polynomial weight degree parameter 11, and
split the zeros at height 5. Use the weight, explicit
formula and normalized main term and error decomposition
in Kadiri's sections 2.3–3.1. The main term is at least
`1/Q`. For zeros on the right half of the strip, Theorem
2.1 gives `1−β≥1/(6.5 log(Q*max(1,|γ|)))`. The two
terms from zero symmetry have exponential factors bounded
by `exp(−L/(6.5 log(Q*max(1,|γ|))))` and `exp(−L/2)`.
Put `E=exp(−L/(6.5 log(5Q)))`. Uniformly in the range,
`QE<0.019` and `Q exp(−L/2)<10^(−400)`. The first
uses the decrease of `ell−9ell²/(6.5(ell+log 5))`
for `ell≥15.62`. The second follows from `ell≥15.62`.

- For `|γ|≤5`, Kadiri's zero-count bound, Lemma 2.4,
  gives `N(1)≤31` and `N(5)≤56` per character, since
  `ell<20`. For `1<|γ|≤5`, equation (2.6) multiplies
  the elementary transform bound by at most 0.42. Thus
  the normalized low-zero sum is at most
  `(0.58*31+0.42*56)*(E+exp(−L/2))<0.8/Q`.
- For `t=|γ|>5`, integrate the logarithmic derivative
  of the exponential bound to get
  `exp(−L/(6.5 log(Qt))) ≤ E*(t/5)²`.
  Indeed its derivative with respect to `log t` is at
  most `9/6.5<2`. Lemma 2.4 gives
  `N(t)≤t*(2 log(Qt)+6)`, so partial summation yields
  `sum_{|γ|>5} |γ|^(−9) < 60/5^8`. Explicitly,
  the sum is at most `9*integral_5^∞ N(t)*t^(−10) dt`,
  and inserting the bound gives the claimed constant
  when `ell<20`. Equation (2.7) and the weight norm
  in (2.2) give a multiplicative factor
  `μ₁₁/10^11` with `μ₁₁/50^11<0.00003`.
  The normalized high-zero sum is thus at most
  `300*0.00003*(E+exp(−L/2))<0.001/Q`.
- The gamma-term integrals in (3.9) satisfy
  `J₀<10` and `J(11)<2`, by bounding the latter
  integrand by `(5+log |t|)/|t|^11` for `|t|>1`.
  Also `μ₁₁/10^11<1500`, so (3.9) bounds that term
  by `500 exp(−L/2)`. For the proper-prime-power error,
  there are at most `exp((L+10)/2)*(L+10)/log 2` pairs
  of bases and exponents at least two in the interval.
  Each normalized summand is at most
  `(23/10)*(L+10)*exp(−L)` by (2.3) and `ν₁₁<23`.
  The correction from induced characters only concerns
  powers of q. Their first powers are below the support,
  and their normalized character coefficients are at
  most two by the triangle inequality. Hence all terms
  remaining after the zeros together contribute less
  than `10^12 exp(−L/2)<0.001/Q` using `L<3600`.


The weighted prime sum is positive, so each reduced class
modulo Q contains a prime at most `exp(36(log q)²+10)`.
For `q≥2477`, the exponent is less than `0.9q−1`,
by checking the lower endpoint and using monotonicity of
`(36(log q)²+11)/q`. This prime bound plus q² is
less than `exp(0.9q)`. The Python verifier checks
`theta(q−1)>0.9q` for every prime in the middle range
using the integer bit length of the exact primorial.
Thus every reduced class supplies a prime smaller
than the earlier prime product by at least q².
[Kadiri, zero-free region and smoothed explicit formula](https://doi.org/10.1090/S0025-5718-08-02084-X)

Together the two sieves, this middle-range estimate and
the large-base estimate prove the representation for
every integer n>24. This is a mathematical proof with
finite computations and published analytic inputs.
The exact H4 leaf still needs a Lean proof that can replay
those inputs under the platform checker.

## Lean bridge for the exact H4 leaf

[ResidueBridge.lean](ResidueBridge.lean) checks against the
unchanged upstream reduction at blob `9be479cf298b` using
Lean 4.33.1. It constructs the least missing prime, proves
the preceding primorial divides n, applies the residue
representative bound, and turns the congruence into a
positive nonsquarefree difference. Its exact H4 implication
uses only `propext`, `Classical.choice`, and `Quot.sound`.

[A394500SmallCover.lean](A394500SmallCover.lean) checks every
reduced square class for the six prime bases below 17,
using separate lemmas and primality certificates. Lean
`-j1` peaked at 1,700,924 KiB for this module. To replay,
compile it as `A394500SmallCover.olean` and place that
directory on `LEAN_PATH` alongside the exact upstream
reduction modules before checking `ResidueBridge.lean`.

[A394500MediumCover.lean](A394500MediumCover.lean) checks the
square classes for q=17, 19, 23 by a Boolean trial-division
certificate. Its correctness lemma uses the square-root
primality criterion and verifies the residue and bound
together. Peak RSS was 4,678,048 KiB under Lean `-j1`. Build
the module as `A394500MediumCover.olean` alongside the small
cover module before replaying the bridge.

[A394500Cover29.lean](A394500Cover29.lean) checks the next
square modulus in slices of at most 120 residues. This
brings peak RSS down to 2,553,336 KiB from over 8 million
KiB for the single-table attempt. Compile it after the
medium cover as `A394500Cover29.olean` before replaying
the bridge.

The same slice verifier checks
[A394500Cover31.lean](A394500Cover31.lean),
[A394500Cover37.lean](A394500Cover37.lean), and
[A394500Cover41.lean](A394500Cover41.lean). Their tables
are generated reproducibly by
`python3 problems/a394500/generate_lean_cover.py BASE`.
The generator supplies candidate representatives and
the Lean kernel checks each slice independently. Compile
these covers as modules alongside `A394500Cover29` before
replaying the bridge.

The next four certificates extend the checked range through
base 59. Generate base 43 with the same command, use
`--limit 250000` for bases 47 and 53, and `--limit 400000`
for base 59. With these modules
loaded, `representation_of_not_dvd_primorial` gives an
unconditional Lean theorem for every `n≥3786` with `59# ∤ n`.

The composed H4 implication uses only the standard axioms.
Its remaining input is `LargeResidueCover`, the prime
representative bound for bases at least 61. The external
computations and analytic estimates above establish that
input mathematically. They still need a kernel-checked
implementation before this bridge can be used in a
submission.

## Bridge to Campbell's unconditional proof

Campbell's November 24 revision proves the full representation
theorem. Lean now checks `exact_H4_of_prime_lt_primorial`
with only standard axioms. The sole remaining premise is
Campbell's strict bound `p < primorial (q − 1)` in each
reduced class modulo `q²` for prime q at least 61. The
primorial divides n, so the strict inequality gives `p<n`
and the congruence forces the positive difference to be a
multiple of `q²`.

The paper verifies the bound by computation through q=14347
and analytically from q=14369. From q=61 through q=14347
there are 1666 prime bases and 105294867894 reduced classes.
Per-residue Lean tables would exceed the checker source limit.
[Campbell, Lemma 2.5 and Proposition 3.5](https://arxiv.org/abs/2609.14714v2)

[A394500QuadraticConductor.lean](A394500QuadraticConductor.lean)
checks the conductor step in Campbell's Lemma 3.3. A unit
that is 1 modulo q has q-th power 1 modulo `q²`. An odd
q-th power fixes any quadratic character, so the character
is trivial on the reduction kernel. Lean concludes that
a nonprincipal real character of odd prime-square level
has conductor q. The change-of-level formula has no
extra Euler factor because both levels have the same prime
divisor, so Lean also proves equality of the two L-functions.
The theorem `real_zero_bound_prime_square` now checks all
of Lemma 3.3 given the prime-modulus estimate from
Bennett et al. That estimate remains an analytic input.

[A394500ProgressionEstimate.lean](A394500ProgressionEstimate.lean)
checks the arithmetic in Campbell's Lemma 3.4. It bounds
the normalized exceptional-zero contribution, converts the
three error terms into positivity of the theta sum for the
specified progression, and extracts a prime from the sum.
It also proves that a prime at most the earlier primorial
is strictly below it for `q≥5`. The progression estimate,
prime-modulus zero bound and uniform numerical cutoff are
still inputs to this route.

[A394500AnalyticCutoff.lean](A394500AnalyticCutoff.lean)
checks Campbell's numerical conditions uniformly for
`q≥14369`, assuming `θ(q)≥0.985q` and taking x to be
the earlier primorial. It proves the bound for `log x`
and bounds each of the three normalized error terms by
one tenth. The proof uses a finite exponential-series
bound at 14369 and elementary inequalities for larger q.
For this cutoff the ordinary theta bound is still a premise.

### Removing the ordinary theta premise for q ≥ 32768

The same module proves `chebyshev_cutoff` using Mathlib's
`Chebyshev.theta_ge`. For q ≥ 32768 the inequality
`log q ≤ 0.058 √q` gives both `0.55 q ≤ log x` and
`16·9.645908801·(log q)² ≤ log x`. The normalized error proof
now works with the weaker linear bound. The exponential in the
exceptional term is at most exp(−20), which still suffices.

[The large-base witness](A394500LargeBase.lean) combines these checks
with `prime_of_progression_estimate` to return the residue and strict
primorial bound required by `exact_H4_of_prime_lt_primorial`. The sole
remaining analytic hypothesis in this range is the lower bound for
theta in the chosen progression, including the exceptional-zero allowance.
This leaves the bases 61 ≤ q < 32768 for a separate certificate or estimate.

With Lean 4.33.1 and Mathlib on `LEAN_PATH`, run from the project root

```bash
d=$(mktemp -d .oma/large-base.XXXXXX)
export LEAN_PATH="$d:$LEAN_PATH"
for m in A394500AnalyticCutoff A394500ProgressionEstimate A394500LargeBase; do
  scripts/capped.sh lean -j3 -DautoImplicit=false -R problems/a394500 \
    -o "$d/$m.olean" "problems/a394500/$m.lean" || break
done
```

Lean reports only `propext`, `Classical.choice` and `Quot.sound` for
`chebyshev_cutoff` and `large_base_witness`.

[The polynomial tail lemma](A394500PolynomialTail.lean)
gives an alternative formal route. Bertrand's postulate
contributes a prime between `floor(n/2)` and n at each
induction step, proving that the earlier primorial
eventually dominates `B*q^k+q²` for any given natural
constants B and k. Lean checks the explicit
`polynomialCutoff B k` and the implication
`exact_H4_of_polynomial_cover` with standard axioms.
To replay that implication, also compile this module as
`A394500PolynomialTail.olean` on `LEAN_PATH`.

This route requires a formal uniform polynomial prime
bound for all reduced square classes and kernel-checked
tables up to its cutoff. The residue-one form of Linnik's
theorem upstream does not supply the required arbitrary
reduced classes.

## Exact H4 from an explicit prime bound

[A394500ExplicitTail.lean](A394500ExplicitTail.lean) checks
`33*(n+1)^5 ≤ primorial n` for every n≥40. The base range
uses `primorial 40`; the induction uses a prime between
`floor(n/2)` and n from Bertrand's postulate. It also
checks that the bound `2*(m log m)^2` at modulus m=q²
implies `p≤32*q^5`. This leaves room for q² below the
earlier primorial for every q≥41.

The theorem `exact_H4_of_explicit_prime_bound` checks the
exact H4 implication with standard axioms. The finite
certificates already cover every smaller prime base, so
this route has a single remaining Lean premise: the explicit
prime bound in every reduced residue class. Bach and
Sorenson prove the bound assuming GRH for Dirichlet
L-functions. GRH and their implication to the bound are
external to this Lean proof. The separate unconditional
mathematical proof above uses different estimates.
[Bach and Sorenson, 1996](https://doi.org/10.1090/S0025-5718-96-00763-6)

To replay the new implication, also compile the module as
`A394500ExplicitTail.olean` on `LEAN_PATH`.
