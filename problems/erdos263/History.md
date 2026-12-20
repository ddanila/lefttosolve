# Erdős 263(i) — backward histories, signed jumps and cancellation

**The unrestricted theorem remains open here.** Under rationality there
are arbitrarily late intervals of any prescribed length on which the
actual reduced tails satisfy all three tests together. The same intervals
avoid both cancellation and reuse of earlier prime factors.
[Density263.simultaneous](Density.lean) proves this in Lean.
The construction below shows why excluding every finite history with a
variable initial rational cannot work.

## A. Reconstruction

Use the full observations of [Routes.md](Routes.md). For a state
$(D,x)=(D_n,X_n)$, the previous state $(s,r)$ and input $h=b_{n-1}$
satisfy $D=hs$ and $hr=s+x$. For positive $D,h$, this is equivalent to

$$h\mid D,\qquad h^2\mid D+hx.$$

[History.lean](History.lean) proves the equivalence, the prefix product
identity and uniqueness of $h$ for fixed $r$. The search uses

$$h=\frac{x+\sqrt{x^2+4rD}}{2r},\qquad
\lceil8x/9\rceil\le r\le\lfloor8x/7\rfloor.$$

Only integral roots with $r\ne x$, $h>2x$ and $h$ in the preceding
dyadic band qualify. Hence the number of branches is at most
$\lfloor8x/7\rfloor-\lceil8x/9\rceil$. For the same $D,x$, distinct
roots $h<k$ give distinct previous observations. In fact for
$f(t)=D/t^2+x/t$, the mean value theorem gives
$k-h\ge h^3/(2D+xh)$ since $f(h)-f(k)\ge1$.
This separation estimate is on paper.

Without a cap on $x$, uniqueness fails even in the bands. Taking
$y=126$ from the [sharpness family](Reduced.md), $x=125$ and
$D=2(253)(127)(128)$ gives $(h,r,s)=(256,126,32131)$ and
$(253,129,32512)$. This example exceeds the start-4 cap $x\le16$.

### Finite searches

Use the bands $[7/8,9/8]$ for input scales and consecutive observation
ratios throughout the indicated history and forward window. At the
central index $n$ require $X_n,X_{n+1}\le2^n$. The earlier observations
have no separate start cap. Each row counts distinct central states by
the number of additional forward edges, starting at zero.

| $n$ | First index constrained | Counts through first empty level |
| --- | --- | --- |
| 3 | 2 | 0 |
| 4 | 3 | 159, 16, 0 |
| 5 | 4 | 196119, 18857, 2194, 252, 76, 9, 2, 0 |
| 6 | 4 | 88136, 8411, 842, 197, 24, 5, 0 |

At 4 the history requirement rejects 294771 of 294930 states, including
$(b_4,X_4,X_5)=(72139,9,10)$. At 5 and 6, scanning only $|b_n-A_n|\le512$
found zero states with one predecessor. The nonzero counts in the table
illustrate the danger of extrapolating from a narrow sample.

For the last two rows, [frontier.py](frontier.py) propagates the
observation cap backwards via $c_{i-1}=\lfloor8c_i/7\rfloor$ and scans
the entire index-4 input band. Each succeeding observation is uniquely
determined if it exists. For index 5 this checks 1753195 initial
possibilities. For index 6 the successive counts are 10207855, 972850,
88136. Every surviving central state had exactly one history of the
specified length, cross-checked by discriminants. The search makes no
claim about when the eventual bands begin. A trajectory satisfying them
only from index 7 onward need not pass any row.

## B. Signed jumps

For $u,p,t$ three successive observations and $b,c$ the two inputs,
$b^2u+t=(b+c)p$. Thus

$$e=t-p\equiv b^2(p-u)=b^2 d\pmod p.$$

[Jump.lean](Jump.lean) handles signed jumps. For every $m\mid p$,
$m\mid e$ iff $m\mid b^2d$. Taking all prime powers gives
$\min(v_\ell(e),v_\ell(p))=\min(2v_\ell(b)+v_\ell(d),v_\ell(p))$
with $v_\ell(0)=\infty$. If $8\mid p$ and $b$ is odd, $e\equiv d$
modulo 8. For odd $m\mid p$ coprime to $b$, the Jacobi symbols
$(e/m)$ and $(d/m)$ coincide, including zero.

For example, a reversal $e=-d$ with $d$ a unit is impossible at a
prime divisor $3\bmod4$ of $p$. More generally, on consecutive clean
steps with odd observations $u,p,t$, put $J_i=(u/p)$. Then
$(t/p)=(-1/p)J_i$, so quadratic reciprocity gives
$J_{i+1}=(-1)^{((p-1)/2)((t-1)/2)}(-1/p)J_i$.
This paper identity propagates a sign, with no contradiction for a
general nonperiodic word. Under reduction, if $g_i=1$ the outgoing
term is $g_{i+1}u_{i+2}$. Dropping that factor can fail even on
$2/5\to3/20\to11/140$ with inputs 4 and 14.

Before choosing $b$, enumeration of all squares modulo $p$ leaves
20 of 36 triples at start 4, 175 of 448 at 5 and 1376 of 4256 at 6.
This includes nonunits. The filter eliminates zero additional exact
edges, since their defining equation already implies it.

## C. Simultaneous density and the remaining obstruction

Write $T_i=u_i/v_i$ in lowest terms and
$g_i u_{i+1}=b_i u_i-v_i$, $g_i v_{i+1}=b_i v_i$.
Separately put $f_i=\gcd(b_i,\operatorname{lcm}_{j<i} b_j)$.
For $z=g,f$ let $E_z(n)$ count indices $i<n$ with $z_i>1$.
[Density263.necessary](Density.lean) proves that for every natural $k$,
eventually

$$k(E_g(n)+E_f(n))<n.$$

Indeed $\prod_{i<n} f_i=P_n/L_n\le G_n=\prod_{i<n}g_i\le X_n$
by the prefix divisibility theorem and $X_n=G_n u_n$.
For either count $2^{E_z(n)}\le X_n$. Apply the ratio bound to
$X_n^{2k}$ and add the two estimates. Thus positive upper density of
repeated factors alone gives an input-only irrationality test.
There must also be arbitrarily late blocks of any length with both
factors one, by counting disjoint blocks. Use one extra step to remove
the outgoing factor in B. Coprimality with $b_i$ follows from
$b_i\mid v_{i+1}$ and reduction at $i+1$.

The LCM argument follows the idea of [Idriss Olivier Bado, Theorem 9.1](https://www.researchgate.net/publication/413940355_Prime-Support_Rigidity_and_Primitive_Pseudo-Greedy_Dynamics_Partial_Progress_on_Erdos_Problem_243).
His LCM includes the initial denominator. Here the input LCM starts at
one and reduced losses are tracked separately. The block argument is
related to [Cook, Lemma 2.4](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf).
We use the exact tail recurrence underlying
[Koizumi's pseudo-greedy formulation](https://math.colgate.edu/~integers/aa28/aa28.pdf).
No general termination conjecture is assumed.

### Why backward depth alone cannot suffice (paper argument)

Fix a large central index $n$, put $N=\lceil3\log_2 n\rceil$,
$U=N^2+1$, $d=N$ and $L=2n+2-N$. Apply the
[finite grid](Reduced.md#why-a-fixed-number-of-consecutive-dyadic-steps-is-insufficient)
starting at $N$. Its size conditions hold since
$\log_2(4^L\prod_{j=0}^L(U+jd))=O(n\log n)$ and $2^N\ge n^3$.
The relative error is at most $4d/U\to0$. Observations $U+jd$
are below $2^{N+j}$ for large $n$, and consecutive observations are
unequal. The grid has no losses, pairwise coprime inputs and constant
jumps $d$. It passes the discriminant and residue tests for nearly
$n$ backward steps and at least $n$ forward edges around the center.

Even an exact history to zero is possible if its initial rational can
change. Put $q=v_0$ from the local grid, set $b_i=1$ for $i<N$,
$D_i=q$ and $X_i=U+(N-i)q$ up to $N$. This joins the grid exactly
and creates no repeated factors. The rational initial tail is $N+U/q$,
with reduced denominator $q$ because $\gcd(U,q)=1$. This only
constructs finite recurrence data. Both $q$ and the threshold $N$
vary, and the early observations need not satisfy the late bands.

The outstanding target is to bound continuation from one fixed reduced
seed with one fixed threshold. A bound uniform over arbitrary fresh
seeds at moving thresholds would have to accommodate the examples
above. Density zero supplies no control of that dependence.

A precise sufficient target uses only the existing finite state space.
For arbitrarily large **fixed** $N$, take each of the finitely many
$(b_N,X_N,X_{N+1})$ allowed by [Frontier.lean](Frontier.lean). Prove
that its deterministic continuation eventually leaves the bands, or
that one of the input or observation ratios fails to converge to one.
The latter alternative is enough even if every fixed-band window survives.
Indeed $D_N=b_N X_N-X_{N+1}$ fixes the rational tail at $N$, and the
next observation lies in an interval shorter than its modulus. No
choice of a different prefix changes that continuation. In particular,
quantifying over all possible earlier prefixes cannot itself strengthen
a fixed-seed test when the initial rational is unconstrained, since ones
can always be prepended.

## Replay

Follow [Routes.md](Routes.md#replay) for the capped Lean run and SMT
checks. This round used 87 axiom reports. See [the extended replay](Quantitative.md#replay) for the current totals. In this directory
run the following for 38 tests and the search tables.

```sh
python3 -m unittest test_reduced test_orbit test_global test_routes test_history
python3 frontier.py
```
