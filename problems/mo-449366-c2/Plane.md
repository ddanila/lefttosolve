# The exceptional exponent fails in the plane

[The line classification](EqualExponents.md) singles out $p=2$. On the
Euclidean plane, **no finite exponent works**, even at orders $0,1,2$.

For each real $1\le p<\infty$ there exists a real-valued
$f\in C^\infty_c(\mathbb R^2)$ with

$$
\Vert Df\Vert_p^2>\Vert f\Vert_p\Vert D^2 f\Vert_p.
$$

Here $\Vert D^k f\Vert_p$ is the $L^p$ norm of the **pointwise multilinear
operator norm**, exactly as in the
[corrected problem](https://github.com/lefttosolve2/open-math-agents/blob/6fd7981c20ff6c57c200312da656849f1d420cb3/statements/mo-449366-c2.lean#L20-L48).
[Lean checks the strict violation](Fixed.lean#L67-L85) and positivity and
integrability at every derivative order. The same $f$ for that $p$
rules out [every coordinate function](Fixed.lean#L86-L104). Indeed, the
three arguments $a(p),a(p)-1/2,a(p)-1$ are equally spaced.
[The restriction from the full statement](Dimensions.lean#L114-L125)
checks the scaling identity at $\theta=1/2$. This gives another disproof
of the universal claim, independent of the two-peak example at $p=1$.

## At exponent two

If one uses the Hilbert–Schmidt norm of the Hessian, the sum of squares
counts both directions of curvature. In our problem the operator norm
only counts the largest singular value. We quantify the difference for
a product $f(x,y)=g(x)g(y)$. The [gradient and Hessian](Plane.lean#L41-L99)
are computed from the Fréchet derivatives on ℝ² with its Euclidean norm.

Write $A=\int g^2$, $B=\int(g')^2$, $C=\int(g'')^2$, and define

$$
r(x)=\max\{0,\min(|g(x)|,|g''(x)|)-|g'(x)|\},\quad R=\int r^2 .
$$

For a symmetric two-by-two matrix with diagonal $a,c$ and off-diagonal
$b$, the reverse triangle inequality bounds its smallest stretch below by
$\max(0,\min(|a|,|c|)-|b|)$. For our Hessian this is at least
$r(x)r(y)$. [The proof](Margin.lean#L18-L113) evaluates the matrix on a
vector and its quarter-turn, whose squared image lengths sum to
$(a^2+2b^2+c^2)$ times the squared length of the vector. This gives
the desired upper bound on the operator norm without using eigenvectors.

[Integrating with Euclidean volume](Integrate.lean#L64-L103) gives

$$
\Vert f\Vert_2^2=A^2,\qquad
\Vert Df\Vert_2^2=2AB,\qquad
\Vert D^2 f\Vert_2^2\le2AC+2B^2-R^2 .
$$

It is therefore enough to prove $2AC<2B^2+R^2$ with $A>0$.
Choose $g(x)=S(x+1)S(2\pi n+1-x)\cos x$ using the [same cutoff as
on the line](Passage.lean#L14-L41). Divided by $n$, each of $A,B,C$
converges to $\int_0^{2\pi}\cos^2x\,dx$. Meanwhile $R/n$ is bounded below
by the integral over a period of $\max(0,|\cos x|-|\sin x|)^2$, which is
positive by continuity at zero. Thus we get a
[strict gap for every sufficiently large integer $n$](Grid.lean#L17-L103).
The [positivity checks](Dimensions.lean#L28-L69) include the second
derivative, by evaluating the mixed derivative where $g'$ is nonzero.

## Other exponents and higher derivatives

For $p\ne2$, any $0<j<m$ and a strict counterexample $g$ on the line,
take the [long strip](Strip.lean#L15-L24)
$f_n(x,y)=g(x)S(y+1)S(2\pi n+1-y)$. For each integer $k\ge0$,

$$
n^{-1/p}\Vert D^k f_n\Vert_p\longrightarrow
(2\pi)^{1/p}\Vert g^{(k)}\Vert_p .
$$

To see this, write $T_k(g,h)=\Vert D^k(g(x)h(y))\Vert_p$.
By evaluation in the first coordinate direction, the product rule and
the triangle inequality, [one step of the recurrence](Cylinder.lean#L41-L85)
is

$$
T_k(g',h)\le T_{k+1}(g,h)\le T_k(g',h)+T_k(g,h').
$$

The base case factors by Fubini. All positive-order derivatives of the
flat cutoff live on the two ends and have bounded $L^p$ norms as $n$
grows. The [limit and strict transfer](Strip.lean#L47-L99) follow by
induction. This proves [failure at every order when $p\ne2$](Fixed.lean#L50-L65).
At $p=2$ the product above proves the midpoint case directly.
A [second construction](AllOrders.md) uses two waves to cover all
$0<j<m$ simultaneously at any fixed $m$, including at $p=2$.

## Independent numerical check

Run `python3 -B problems/mo-449366-c2/plane.py` from the repository root.
It uses only the Python standard library. The [quadrature](plane.py)
computes the operator norm of the symmetric Hessian from its two
eigenvalues, including the taper at each end. It also checks the bound
with $R$ above. The sufficient gap is $(2B^2+R^2-2AC)/n^2$.

| Periods per axis | Ratio $\Vert Df\Vert_2^2/(\Vert f\Vert_2\Vert D^2 f\Vert_2)$ | Sufficient gap |
|---:|---:|---:|
| 1 | 0.580166 | −360.039 |
| 100 | 1.132198 | −1.715 |
| 10,000 | 1.192301 | 1.273 |

As a check, on the periodic interior the operator norm is
$|\cos x\cos y|+|\sin x\sin y|$. Its mean square is $1/2+2/\pi^2$,
so the ratio approaches $(1/2+2/\pi^2)^{-1/2}\simeq1.192979$.
The bound proved in Lean only needs a positive loss. The decimal
values and the exact limiting ratio in this paragraph are independent
checks, separate from the [Lean verification](README.md#verification).
