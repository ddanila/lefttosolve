# When do equal exponents give a log-convex sequence?

The [submitted disproof](../../proofs/mo-449366-c2.lean) of
[MO 449366-c2](https://lefttosolve.com/p/mo-449366-c2) uses one explicit
function and $p=1$. What happens away from that endpoint? Here is a
classification in Lean for smooth compactly supported **real functions
on the line**, with **the same finite exponent** at all three orders.

Write $N_k=\Vert f^{(k)}\Vert_{L^p(\mathbb R)}$, using
[the problem's iterated Fréchet derivative](https://github.com/lefttosolve2/open-math-agents/blob/6fd7981c20ff6c57c200312da656849f1d420cb3/statements/mo-449366-c2.lean#L20-L48).
For any fixed integers $0<j<m$ and real $1\le p<\infty$,

$$
\left(\forall f\in C^\infty_c(\mathbb R),\
N_j^m\le N_0^{m-j} N_m^j\right)
\quad\Longleftrightarrow\quad p=2 .
$$

This is [every_order](Orders.lean#L262-L271). Three refinements are useful.

* **One counterexample for many tests.** Fix $m$. Take any finite set of
  exponents in $[1,2)$, or any finite set in $(2,\infty)$. A
  [single nonzero smooth compact input](Waves.lean#L87-L115) reverses the
  inequality strictly at **all** those exponents and **all** interior
  orders $j$. Every relevant norm is finite and positive.
* **Sharp and unattained.** At $p=2$ every nonzero input satisfies
  [strict inequality](Tight.lean#L75-L92). The supremum of
  $N_j^m/(N_0^{m-j}N_m^j)$ is [exactly 1](Tight.lean#L116-L142).
* **One function for the whole sequence.** For any anchor $v\in\mathbb R$,
  every nonzero input admits a positive $F$ on the whole real line
  with convex logarithm satisfying $F(v-k)=N_k$ at every integer
  $k\ge0$ [if and only if $p=2$](Envelope.lean#L75-L123).
  Even if one only requests a profile through orders $0,1,2$ and
  lets $v=a(p)$ for an arbitrary coordinate function $a$, the
  [same equivalence holds](Midpoint.lean#L235-L248).

For the [corresponding plane problem](Plane.md), even $p=2$ fails.
Mixed exponents are outside this classification.
The disproof of the universal question needs just one dimension. The
results here concern the factor **one**. At $p=1$, $j=1$, $m=2$, the
[best squared factor is 2](README.md#exactly-how-large-a-constant-is-needed).
We make no claim to determine all other sharp constants or to priority
for the classical inequalities. See the [Landau–Kolmogorov overview](https://mathworld.wolfram.com/Landau-KolmogorovConstants.html)
and [Stein's paper](https://doi.org/10.2307/1970066).

## Detect the failure on one period

Set $g_t(x)=\cos x+t\cos(3x)$ and
$A(t)=\int_0^{2\pi}|g_t(x)|^p\,dx$. Since

$$
g_t(x)=\cos x\,\big(1+t(4\cos^2x-3)\big),
$$

the parenthesized factor stays positive when $|t|<1/4$. We can
[differentiate under the integral](Variation.lean#L47-L104) without
differentiating an absolute value at a moving zero, even for $p=1$.
Integrating the derivative of $4p\sin x\cos x\,|\cos x|^p$ gives

$$
(p+2) A'(0)=p(p-2)A(0),\qquad A(0)>0.
$$

[This identity](Variation.lean#L105-L177) explains the exceptional exponent.

Each differentiation shifts the argument by a quarter-period and
multiplies the coefficient of the third harmonic by $-3$. Hence
$\int_0^{2\pi}|g_t^{(k)}|^p=A(w_k t)$ for $w_k=(-3)^k$.
The right side minus the left side in the inequality for the $p$th
powers of the norms is

$$
D(t)=A(t)^{m-j}A(w_mt)^j-A(w_jt)^m .
$$

At zero, $D(0)=0$ and [its derivative](Orders.lean#L89-L114) is

$$
D'(0)=A(0)^{m-1} A'(0)
\big[(m-j)+j w_m-m w_j\big].
$$

The bracket always has the sign of $w_m$. Indeed
$m3^j+(m-j)<j3^m$ follows from $3^{m-j}\ge1+2(m-j)$ and $j\ge1$.
[Lean checks the sign](Orders.lean#L49-L81). Choose $a=1$ for $p<2$
and $a=-1$ for $p>2$. Then for all sufficiently small $s>0$ the choice
$t=w_m a s$ gives $D(t)<0$. The sign works for every $j$ at once.

## Turn the periodic test into a compact one

With Mathlib's [smooth transition](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L144-L234)
$S$, take

$$
f_{t,n}(x)=S(x+1)S(2\pi n+1-x)g_t(x).
$$

On the interior there are $n$ full periods. At the two ends the functions
are fixed up to translation. For every $k$, the [exact integral](Passage.lean#L111-L148)
of $|f_{t,n}^{(k)}|^p$ equals $n A(w_kt)+E_k$, where $E_k$ depends on
$p,t,k$ and is independent of $n$. After division by $n$ the edge terms
vanish in the limit. A strict periodic violation therefore survives for
all sufficiently large $n$. Take the [finite intersection](Waves.lean#L67-L86)
of the small-step conditions, then of the large-period conditions.
This order of choices allows one common test function.

## Why the positive case is strict

For $p=2$ and any real $b$, [integration by parts](Midpoint.lean#L25-L69)
gives

$$
\Vert bf+f''\Vert_2^2=b^2 N_0^2-2bN_1^2+N_2^2 .
$$

At $b=N_1^2/N_0^2>0$ the left side is positive for nonzero $f$.
Otherwise $b f+f''=0$, so $b f^2+(f')^2$ would be constant and vanish
outside the support. [This forces $f=0$](Tight.lean#L14-L59).
It follows that $N_1^2<N_0N_2$. The same argument applies to every
derivative since no derivative of a nonzero compact input vanishes
identically. The sequence $u_k=\log N_k$ has strictly increasing
successive differences, giving strict inequality for all chords.
Conversely, using $t=0$ in the cutoff construction gives
$a_k(n)=N_k(f_{0,n})/n^{1/p}\to A(0)^{1/p}$ for **every** $k$.
Thus the ratio tends to 1, proving sharpness at $p=2$.

Finally let $L_i(x)=u_i+(x-i)(u_{i+1}-u_i)$. Increasing slopes imply
$L_i(k)\le u_k$ at each integer $k\ge0$. At any real $x$, choosing an
integer $k>x$ bounds every $L_i(x)$ above by $u_k+(x-k)(u_1-u_0)$.
The [supremum is finite and convex](Envelope.lean#L14-L74), and
$F(t)=\exp(\sup_i L_i(v-t))$ interpolates every required value.

## Reproduce the checks

Use the [pinned Lean replay](README.md#verification) for the submitted file and
all companion modules. No site submission is required for these extensions.

The independent [numerical diagnostic](waves.py) uses only the Python
standard library. Run `python3 problems/mo-449366-c2/waves.py`.
It checks the slope identity, 450 triples with $m=2,\ldots,10$ and
ten values of $p$ from 1 through 8, and five compact examples with
$j=1$, $m=2$, $n=10^7$. At $p=1.5$, $t=0.001$ the sampled ratio is
about 1.00227. At $p=3$, $t=-0.001$ it is about 1.00315. At $p=2$,
$t=0$ it is about 0.99999924. These decimal values and specific parameter
choices are diagnostics. Lean proves the statements with quantifiers over
sufficiently small steps and sufficiently large numbers of periods.
