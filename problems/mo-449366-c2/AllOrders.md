# One planar example defeats every intermediate order

Fix any real $1\le p<\infty$ and an integer $m\ge 2$. For smooth real
functions on the Euclidean plane let $Q_k$ be the $L^p$ norm of the
**operator norm** of the $k$th Fréchet derivative, with $Q_0=\|f\|_p$.
There exists **one** $f\in C^\infty_c(\mathbb R^2)$ with every
$Q_k$ finite and positive such that

$$
Q_j^m>Q_0^{m-j}Q_m^j \qquad(0<j<m).
$$

See [Tilt.every_chord](AllOrders.lean#L111) and
[Tilt.every_profile](EveryProfile.lean#L44). The same $f$ works for
every coordinate function $a$ in the [original interpolation problem](README.md).
The weighted mean of $a(p)$ and $a(p)-m/2$ with weights $1-j/m,j/m$
is $a(p)-j/2$, so convexity of the logarithm would force the reverse
weak inequality. In particular $a(p)=1/p$ gives the required scaling
with $q=p=r$ and $\theta=j/m$.

For $p\ne2$, the [construction on the line](EqualExponents.md) already
violates all these inequalities. Multiply by a long smooth cutoff in the
second coordinate and use [convergence on a strip](Strip.lean). Finitely
many strict inequalities persist together. This leaves $p=2$, precisely
the exponent where **all** the inequalities hold on the line.

## Two frequencies at exponent two

The [earlier product example](Plane.md) gives a large gap at the
midpoint. To handle arbitrary orders, take the periodic function

$$
g(x,y)=\cos(Kx)+t\cos(x+By),\qquad K=4m,\quad B=K^m,
$$

where $t>0$ is small. Write $W_k$ for the integral of the squared
operator norm of $D^k g$ over one $2\pi$ by $2\pi$ square and
$A=(2\pi)^2/2$. The [three integral estimates](Mass.lean#L53) are

$$
\begin{aligned}
W_0 &= A(1+t^2),\\
W_j &\ge A\big(K^{2j}+(1+B^2)t^2\big) && (j\ge1),\\
W_m &\le A\big(K^{2m}+(2+9m^2B^2)t^2\big).
\end{aligned}
$$

The upper bound is the key. A direct triangle inequality could charge
the second wave a factor of order $B^{2m}$. The maximizing direction
for the first wave largely suppresses this effect.

## Controlling the operator norm

Let $X,Y$ be the coordinate functionals. At order $k$, the
[derivative tensor](Modes.lean#L49) is

$$
T=aX^{\otimes k}+b(X+BY)^{\otimes k},\quad
a=K^k\cos(Kx+k\pi/2),\quad b=t\cos(x+By+k\pi/2).
$$

For $k\ge 1$, fix all but one arguments at the horizontal unit vector.
The remaining linear form has coordinates $(a+b,Bb)$, giving the
[lower bound](Projection.lean#L11) $\|T\|^2\ge(a+b)^2+B^2 b^2$.

Now take $k=m$, $H=(1+B)^m$, and any tuple of unit vectors $v_i$.
Set $q=\max_i|Yv_i|$. The factor with maximum vertical component gives
the first of these bounds. Expand the second product one factor at a
time to get the second bound, separating its terms linear in $q$.

$$
\left|\prod_i Xv_i\right|\le 1-q^2/2,\qquad
\left|\prod_i(X+BY)v_i-\prod_i Xv_i\right|\le mBq+Hq^2.
$$

Put $C=|a+b|$. If $C\ge8H|b|$, then
$|T(v)|\le C+mB|b|q-Cq^2/4$. Completing the square and using
$mB|b|\le C/8$ gives $\|T\|^2\le (a+b)^2+9m^2B^2b^2$.
The case $C=0$ under this hypothesis gives the zero tensor.
Elsewhere one can use a larger coefficient, obtaining the
[pointwise estimate](Projection.lean#L43)

$$
\|T\|^2\le(a+b)^2+9m^2B^2 b^2+
36H^2t^2\,\mathbf{1}_{\{|a|\le (8H+1)t\}}.
$$

The exceptional strip shrinks to the zero set of a cosine.
[Dominated convergence](Frequency.lean#L80) makes the integral of the
last term at most $At^2$ for all sufficiently small $t>0$. The integral
of $ab$ vanishes by integrating first in $y$. Each squared cosine has
mean $1/2$. This proves all three integral estimates.

## Why these frequencies work

Compare $W_j/K^{2j}$ with the common level $L=A(1+K^2t^2)$.
The zeroth order is below $L$, and the highest order is at most $L$
since $2+9m^2B^2\le K^2 B^2$. Every interior order lies strictly above
it since $K^{2j+2}\le B^2<1+B^2$. Thus
[$W_0^{m-j}W_m^j<W_j^m$](Choose.lean#L64) for all $0<j<m$.

## Making the examples compact

Let $S$ be Mathlib's smooth transition from 0 to 1, and set
$\eta_n(y)=S(y+1)S(2\pi n+1-y)$. The final example is
$g(x,y)\eta_n(y)\eta_l(x)$. Its value at the origin is $1+t$.

First integrate the squared norm of each derivative of $g\eta_n$
over one period in $x$ and all $y$. There are $n$ copies of the central
integral and two fixed edge integrals by periodicity. Dividing by $n$
gives a [limit of $W_k$](Rectangles.lean). Choose one $n$ preserving all
the strict inequalities. With $n$ fixed, repeat the argument in $x$,
now integrating over the whole plane. After division by $l$, the
[limit](Box.lean#L60) is the preceding strip integral. Take a common
$l$ and remove the squares. Only a finite intersection of eventual
conditions is needed at either step.

## Reproduction and scope

[Rebuild the Lean proofs](README.md#verification) or run
`python3 problems/mo-449366-c2/tilt.py` independently. The latter checks
780 coefficient comparisons through $m=40$ and 2,106 rational
evaluations of the multilinear forms, including the strip boundary.

For that diagnostic, one can take $t=B/(72H^2(8H+1))$. Indeed the
fraction of a cosine period where $|\cos|\le r$ is
$2\arcsin(r)/\pi\le r$ for $0\le r\le1$ by convexity of arcsine.
At this choice $r=1/(72H^2)$, so the exceptional cost is at most
$At^2$. This explicit scale is an auxiliary calculation. Lean proves
the result for all sufficiently small positive $t$ and chooses the two
cutoff lengths by convergence.

The example may depend on $p$ and $m$. The endpoint orders are $0,m$.
The [next argument](Mixed.md) turns these strict gaps into counterexamples
with three distinct exponents. The best constants on the plane and
other tensor norms are outside the scope of this argument.
