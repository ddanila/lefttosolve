# A399321 and Volchkov's criterion

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/131022)
asserts `π(1+γ)/32 = I2 - I1`, where `I1` is Volchkov's iterated
zeta integral and `I2` integrates `1 - ∑ₙ K(nx)` over positive `x`.
The kernel is `K(t) = (1-12t²)/(1+4t²)³`.

Write `F(t) = t/(1+4t²)²`, so `F' = K` and the integral of `K`
on the positive half-line is zero. The term at `n = 0` cancels the 1
in the integrand of `I2`. For any cutoff `ε > 0`, termwise integration
on `[ε,∞)` is justified by `K(nx) = O((nx)^(-4))` there. It gives

```text
-∑_{n≥1} ∫_ε^∞ K(nx) dx
  = ∑_{n≥1} F(nε)/n
  = ε ∑_{n≥1} (1+4(nε)²)^(-2).
```

The integrand is bounded near zero. Indeed, the absolute discrepancy
between `x ∑_{n≥1} K(nx)` and the integral of `K` is at most
`x ∫₀^∞ |K'(u)| du`, by summing the errors on intervals of length
`x`. Dividing by `x` bounds the original sum uniformly. At infinity
the integrand is `O(x^(-4))`. Thus the improper limit also computes
the Lebesgue integral used by the platform.

The right-endpoint sums converge as `ε → 0` to the integral of
`(1+4u²)^(-2)`, which is `π/8` by `2u = tan θ`. As a numerical
check, summing to `nε = 100` at steps 0.1, 0.01 and 0.001 gives
0.34269906, 0.38769906 and 0.39219906, with an omitted tail below
`1/(48·100³)` at each step.

Substituting `I2 = π/8` turns the merged identity into
`I1 = π(3-γ)/32`, precisely the equality proved equivalent to the
Riemann hypothesis by [Volchkov](https://umj.imath.kiev.ua/index.php/umj/article/view/5435).
