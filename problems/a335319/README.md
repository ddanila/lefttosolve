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

For each needed integer `s ≥ 2`, apply Euler–Maclaurin at `N=128`
through `B_128` to the zeta sum. All explicit terms are rational.
The integral remainder has absolute value at most
`|B_128| * (s)_(127) / (128! * N^(s+127))`, where
`(s)_(127)` is the rising factorial. This follows by bounding the
periodic Bernoulli polynomial by `|B_128|) using its cosine series,
then integrating the absolute 128th derivative of `x^-s`.
[NIST Euler–Maclaurin formula](https://dlmf.nist.gov/25.2) · [Bernoulli Fourier series](https://dlmf.nist.gov/24.8)

The [checker](check_enclosure.py) multiplies the rational bounds
by the exact small-prime factors, then propagates positive intervals
using outward rounding at multiples of `10^-150`. It reads the
exponents and target directly from the merged reduction. The final
interval has width `38791 * 10^-150` and lies inside the H2 interval
of radius `10^-100` around the stated center. The arithmetic is
exact. The next formal step is to connect this rational certificate
to Lean's infinite zeta sums.
