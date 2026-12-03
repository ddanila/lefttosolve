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
argument has yet to be formalized in Lean. H2 still needs a certified
enclosure for the finite zeta product.
