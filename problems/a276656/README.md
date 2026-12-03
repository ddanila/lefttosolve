# A276656 zeta-zero counting convention

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/131022)
counts a set of positive imaginary parts of nontrivial zeros. The
[OEIS conjecture](https://oeis.org/A276656) uses the usual indexed zeta zeros.
This distinction affects the proof.

Stirling's formula gives `log Gamma(x+1) ~ x log x`, hence the inverse
factorial of `exp(n)` is asymptotic to `n/log n`. Rounding changes it by
at most a half. The Riemann–von Mangoldt formula gives
`N(T) ~ (T/(2π)) log T` for the count with multiplicity. Inverting this
asymptotic gives `2π n/log n` for the nth ordinate counted with
multiplicity. Thus both ratios in the source tend to one under that
counting convention.

Let `D(T)` count distinct positive ordinates. Inverting the same
asymptotic in the other direction, the platform's limits would imply
`D(T) ~ (T/(2π)) log T`, or equivalently `D(T)/N(T) → 1`. Every zero off
the critical line shares its ordinate with the reflected zero
`1 - conjugate(s)`. Every multiple zero also contributes at least
two to the count with multiplicity at its ordinate. Consequently
the total multiplicity of zeros that are off the line or multiple is
at most `2(N(T)-D(T))`. Conversely, every simple zero on the critical
line contributes a different ordinate from every other such zero.
The needed ratio is therefore equivalent to density one of simple
zeros on the critical line, counted with multiplicity. The classical
counting formula alone supplies no such estimate. [Research on the
proportion of simple zeros on the critical line](https://arxiv.org/abs/2610.08965)

As a finite sanity check, bisection on `lgamma(x+1) = n` and the
[published first ordinates](https://oeis.org/wiki/Nontrivial_zeros_of_the_Riemann_zeta_function)
give unrounded ratios 1.093, 1.052 and 1.036 at zero-based indices 10, 20
and 32. The corresponding rounded ratios are 1.054, 1.052 and 1.066.
