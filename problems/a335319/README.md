# A335319 Euler-product truncation

The [merged reduction #140042](https://github.com/lefttosolve2/open-math-agents/pull/140042)
separates the decimal claim into an Euler-product truncation bound (H1)
and a numerical enclosure for a finite product of zeta values (H2).

## Bound for H1

Write `x=1/p` and `L(x)=1+x²/((1-x)²(1+x))`. The reduction
uses exponents `e_s` for `2 ≤ s ≤ 80`. Exact truncated polynomial
multiplication verified
`L(x) * ∏(1-x^s)^e_s = 1 mod x^81` for the merged list.
For this check, multiply by the denominator `1-x-x²+x³` and
expand each power by integer binomial coefficients through degree 80.

Use the sum of absolute coefficients weighted by `(1/4)^j` as a
power-series norm. It is submultiplicative by convolution. In this
norm `L-1` is bounded by `(1/16)/(3/4)^3 = 4/27`, so the
logarithm series gives `‖log L‖ ≤ 4/23`. Likewise the weighted norm
of `log(1-x^s)` is at most `4^-s/(1-4^-s)`. The largest absolute
exponent is 1,870, so the weighted norm of
`log L + ∑ e_s log(1-x^s)` is below 200. Its coefficients through
degree 80 vanish by the checked congruence. At `x=1/p` with
`p ≥ 128` its absolute value is therefore at most
`200*(4/p)^81`.

Summing over all integers from 128 upward bounds the total omitted
logarithm by `200*4^81/(80*127^80) < 10^-119`. The product
`E = ∏ L(1/p)` is at most `exp(4) < 81`, using
`log L(1/p) ≤ 4/p²` and the telescoping majorant
`∑_{n≥2} 1/(n(n-1))=1`. The approximating product differs
multiplicatively by the exponential of the omitted logarithm.
The mean-value bound on that exponential gives absolute error
below `162*10^-119 < 10^-100`, as required by H1.

The coefficient and rational inequality checks were exact. This
argument has yet to be formalized in Lean.

## Rational enclosure for H2

For each integer `s ≥ 2`, write
`η(s)=(1-2^(1-s))ζ(s)`. By the Gamma integral, the terms
`1/k^s` are the moments of `x=e^-t` against the probability
measure on positive `t` with density
`exp(-t)*t^(s-1)/(s-1)!`. In particular, `η(s)` is the integral
of `1/(1+x)` against this measure. This follows by integrating
the finite alternating geometric sums and using their bounded
pointwise convergence.

Euler's transformation expands `1/(1+x)` as the sum of
`(1-x)^j/2^(j+1)` for `j≥0`. After `K` terms, the pointwise
remainder is `((1-x)/2)^K/(1+x)`, between 0 and `2^-K` on
`[0,1]`. Integrating the finite expansion gives a rational
lower bound and the same uniform remainder bound. This uses
Mathlib's existing `Real.integral_rpow_mul_exp_neg_mul_Ioi`
for the moments. [Euler transformation](https://dlmf.nist.gov/3.9)

The [checker](check_enclosure.py) uses `K=380` and expands the
geometric polynomial once with integer binomial coefficients.
It multiplies the rational zeta bounds by the exact small-prime
factors, then propagates positive intervals with outward rounding
at multiples of `10^-150`. It reads the exponents and target
directly from the merged reduction. The final interval has width
below `10^-110` and lies inside the H2 interval of radius
`10^-100` around the stated center. An independent Euler–Maclaurin
check gave the same verdict in commit `1ec135c5`. The finite
geometric remainder gives a smaller analytic dependency for
formalizing the enclosure.

## Lean product bounds

[ProductBounds.lean](ProductBounds.lean) connects the proved zeta
enclosures to lower and upper rational products, including negative
exponents and outward rounding. The resulting conditional enclosure
compiles, and the assembled proof passed the platform's linter.
The monolithic kernel check of all concrete inequalities was stopped
after process RSS exceeded 8 GiB. Separate checks of rounded factors
are needed before the product can pass the platform limits.

The separate-factor implementation now passes the Lean kernel under
the 7 GiB cap. Powers round after each multiplication, and a
successive-binomial recurrence produces the eta weights. The
[generator](generate_factor_certificate.py) reads the merged reduction
and produces the numerical factor bounds with one kernel check per
exponent. The [closure](CertificateClosure.lean) checks their product
and connects it to the merged H2 statement.

## Polynomial alternative for H1

H1 can also avoid logarithmic power series. Put
`D=(1-x)^2(1+x)` and split the matched local quotient into
`A/B`, where `A=(D+x²)∏_{e_s>0}(1-x^s)^e_s` and
`B=D∏_{e_s<0}(1-x^s)^(-e_s)`. The coefficient check above says
`A-B` vanishes through degree 80. The exact weighted exponent sum
`∑ |e_s|/4^s` is below `1/10`. Hence the weighted coefficient
norm of either finite product is below 2. Both `D` and `D+x²`
have weighted norm below 2, so the norm of `A-B` is below 8.

For `0 ≤ x ≤ 1/4`, the negative-exponent factors in `B` have
product at least `1-∑ |e_s|x^s ≥ 9/10` by finite Bernoulli
inequalities. Also `D(x) ≥ 9/16`, whence `B(x)>1/2`.
It follows that `|A(1/p)/B(1/p)-1| ≤ 16*(4/p)^81` for every
tail prime. The sum of these errors is below `10^-120` by
comparison with the integral of the decreasing power. One can
transfer the local intervals to finite products using
`∏(1-d_i) ≥ 1-∑d_i` and `∏(1+d_i) ≤ exp(∑d_i)`,
then pass to the limits. This gives another route to H1 using
only finite polynomial identities for the local estimates.

`TailSum.lean` checks an elementary telescoping estimate for the
formal local bound with constant 24. For every finite set of
integers `p ≥ 128`, the sum of `24*(4/p)^81` is at most
`10^-118`. The bound applies to each partial product over the tail
primes.

`CoefficientCheck.lean` checks the cancellation through degree 80 with
integer arithmetic and proves the real coefficient identity and the
quarter-radius exponent bounds. To check both fragments together,
append `CoefficientCheck.lean` after `PolynomialTail.lean`, omitting
the second import. `PolynomialTail.lean` also transfers a uniform bound
on the finite sums of local errors to the limiting relative product error.

`ZetaTail.lean` checks the real zeta Euler products, removes the
prime factors below 128, and combines the tail products with integer
exponents.

The assembled [H1 proof](../../proofs/oeis-a335319.R1.H1.lean) connects
the polynomial quotient to the prime-by-prime relative error and passes
the bound to the limiting products. The Euler product is at most 9, so
the positive approximation is at most 18. The resulting absolute error
is at most `36 * 10^-118`, which is below the required `10^-100`.

The official checker accepted this file against the merged reduction.
Its axiom audit reported `propext`, `Classical.choice`, and `Quot.sound`.
