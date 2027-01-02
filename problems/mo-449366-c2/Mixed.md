# Distinct exponents and strict interpolation parameters

The [short disproof](README.md) takes $p=q=r=1$ and $\theta=j/m$.
Could the proposed interpolation work if the exponents were distinct,
or if the parameter were strictly inside its allowed range?

**Both restrictions still allow counterexamples.** Write $Q_k(t)$ for
the $L^t$ norm of the pointwise operator norm of the $k$th derivative of
$f$ on the Euclidean plane. Fix any real $x\ge1$ and integer $m\ge2$.
There are a smooth, compactly supported $f$ and a $\delta>0$ such that
for **every** triple

$$
x<q<r<p<x+\delta
$$

and **every** integer $0<j<m$, there is a parameter $j/m<\theta<1$ with

$$
\frac1p-\frac j2=(1-\theta)\frac1q+\theta\left(\frac1r-\frac m2\right),
\qquad Q_j(p)>Q_0(q)^{1-\theta} Q_m(r)^\theta.
$$

All three norms are finite and positive. Neither $a(t)=1/t$ nor $a(t)=t$
allows a log-convex function taking these values at the proposed points,
even if each triple can use its own function. The theorem also covers
$r<q<p$ in the same interval. See
[Mixed.open_range](OpenRange.lean#L28) and [the parameter calculation](Scaling.lean#L60).

## The proof

Start with the [simultaneous strict violations at exponent $x$](AllOrders.md).
The length from the middle argument to the zeroth order argument and
the length from the highest order argument to the middle one are

$$
L=\frac j2+a(q)-a(p),\qquad
R=\frac{m-j}2+a(p)-a(r).
$$

For $L,R>0$ log-convexity requires

$$
(R+L)\log Q_j(p)\le R\log Q_0(q)+L\log Q_m(r).
$$

At $q=p=r=x$ the reverse inequality holds strictly for all the
intermediate orders. Each $Q_k$ is [continuous in the exponent](Varies.lean).
Near $x$, the integrable sum of the powers at $x/2$ and $2x$ dominates
the variable power. The [strict gaps persist together](Gap.lean#L66)
under small perturbations of the exponents and the lengths. Both named
coordinate functions are 1-Lipschitz on $[1,\infty)$.

In reciprocal coordinates, $\theta=L/(L+R)$ gives the exact scaling.
Since $p$ exceeds both $q$ and $r$, we have $L>j/2$ and
$0<R<(m-j)/2$. Thus $\theta>j/m$. The raw coordinate uses its own
geometric weight, which generally differs from $\theta$.

## Even discontinuous coordinates

[Mixed.uncountable](Interior.lean#L22) lets us choose any finite list of
coordinate functions **after fixing the input**. For every $\varepsilon>0$
there is an uncountable set $S\subset (x,x+\varepsilon)$ such that
**all** $q,r,p\in S$ with $q<r<p$ violate every profile in the list,
at every $0<j<m$. The same conclusion holds when $q$ and $r$ are reversed.
This time $S$ can depend on the list.

First restrict the interval to the radius of the strict gaps. Include
the reciprocal function in the list. For each coordinate, partition
the remaining exponents by the integer part of $a(t)/\delta$.
One of the countably many cells is uncountable. Keep it and repeat
for the next coordinate. Now every coordinate difference is smaller in
absolute value than the allowed perturbation, and no measurability
assumption on the coordinates was needed. See [the selection proof](Cells.lean).

Choosing any three distinct points gives
[a counterexample for each proposed coordinate](Interior.lean#L49).
[Mixed.no_profile and Mixed.neither](OpenRange.lean#L51) apply that result
directly to the exact Left to Solve statement. This second route to the
signed conclusion uses only strict mixed-exponent instances.

## A numerical example

Run `python3 problems/mo-449366-c2/mixed.py` to integrate the product of
[two smoothly tapered cosines](Plane.md) with 10,000 periods on each axis.
Here $j=1,m=2,q=2.001,r=2.005,p=2.01$. The weight and scaling calculations
are rational. The norms are numerical, with the two grid resolutions
agreeing within relative error $10^{-4}$.

| Coordinate | Weight assigned to the highest derivative | Middle norm divided by interpolated norm |
|---|---:|---:|
| Reciprocal | $54001467/107628934$ | 1.0500734 |
| Raw | $491/996$ | 1.0546424 |

The numerical example illustrates the strict gap. The Lean results use
continuity and existence, without relying on these approximations. The
usual Gagliardo–Nirenberg inequalities allow a multiplicative constant.
