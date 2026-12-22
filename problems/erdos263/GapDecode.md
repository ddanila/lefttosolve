# Erdős 263(i) — signed reconstruction from the Sylvester gap

**The unrestricted problem remains open.** For positive integer inputs
with $A_i/b_i\to1$ and $A_i=2^{2^i}$, rationality is equivalent to an
eventual test on three consecutive inputs. The [earlier triple
criterion](Global.md) already established that principle. The signed
version below verifies the continued-fraction recovery in Lean, uses a
smaller search range, and exposes the cancellation and next signed
carry. It also gives a separate common divisor obstruction.

## Local decoder

At index $i$ write $b=b_i$, $B=b_{i+1}$ and $F=b^2-b+1-B$.
Require $2\cdot2^i<b$. Search for a reduced fraction $c/m$ with

$$
 0<m<2^i,\qquad 0<2|c|<m,\qquad 2|R|<m,
 \qquad R=b^2 c-Fm.
$$

[GapDecode.lean](GapDecode.lean) proves uniqueness and that any
success is a continued-fraction convergent of $F/b^2$. Indeed the
error is less than $1/(2b^2)$ and two distinct candidates would
differ by at least $1/(m_1 m_2)>1/b^2$. Both signs are allowed.
An exact Sylvester step $F=0$ cannot pass. An exact residual $R=0$
may pass once, but then the next carry would have to vanish.

For a rational series let $u_i/v_i$ be the reduced tail starting at $i$.
The [signed division identity](SignedDivision.lean) yields

$$
 m=g_i u_{i+1},\qquad c=m-u_i,\qquad R=g_i c_{i+1}.
$$

Here $g_i$ is the actual cancellation when subtracting $1/b_i$.
Coprimality follows from $bu_i=v_i+m$. The [prefix product
bound](Horizon.lean) gives $m^k<2^i$ eventually for each fixed
positive $k$. The rate $m/u_i$ tends to one, so eventually
$4|c|<u_i$ and the same holds at the next index. The numerator
$u_i$ escapes to infinity, ruling out $c=0$ since then $u_i$ divides
$v_i$. This verifies every test for all sufficiently late pairs.

## From two hits to one compatible state

Let the next hit be $c'/m'$. The link equation is

$$
 R(m'-c')=mc'.
$$

With $g=\gcd(m,b^2)=\gcd(m,R)$ the full reconstruction is

$$
 u_i=m-c,\quad v_i=b(m-c)-m,\quad
 u_{i+1}=m/g,\quad c'=R/g,\quad m'=(m+R)/g .
$$

Indeed $c'/m'=R/(m+R)$ and both sides reduce uniquely. In the
rational orbit these formulas follow from the exact cancellation
identity [Reduced263.cancel](Reduced.lean). A prescribed $b,c,m$
forces the integer $F$ by rounding $b^2 c/m$ to nearest, excluding
half ties. This makes the transition computable with integer division.

[GapChain.lean](GapChain.lean) proves that a linked pair implies
the earlier triple test on this very window. The old witnesses start
with $u=m-c$, $p=m$, $t=m+R$. With $C=b_{i+2}$ put
$s=(B+C)t-B^2m$. The link gives $m'(s-t)=tR'$ and hence
$t<2s<3t$. Also $2t<3m<B$ by the two index caps. This transfers
the existing deterministic continuation and telescoping argument
without requiring a known starting index.

Conversely, a rational sum supplies the two true carries and hence
linked hits on every sufficiently late triple. This is an eventual
equivalence. In particular a finite failure alone cannot disprove
rationality.

## A common divisor test

[GapGrowth.lean](GapGrowth.lean) shows that for
$H_i=\gcd(b_i^2,|F_i|)$, every accepted triple has $2H_i<m$.
The common divisor divides $R$, and a link with a nonzero next carry
forces $R\ne0$. Combining with the product bound proves

$$
 \text{rational sum}\quad\Longrightarrow\quad
 \forall k\in\mathbb N,\quad (2H_i)^k<2^i\quad\text{eventually}.
$$

Thus any fixed $k$ with infinitely many violations suffices for
irrationality. This test needs only consecutive inputs.

## Stress tests and the remaining obstruction

[GapStep.lean](GapStep.lean) proves the prediction formulas even
on a single linked triple, with no rationality assumption. It also
proves that the [clean grid construction](Reduced.md) with increment
one passes whenever the size caps hold. There $c=R=1$, $m=u+1$ and
$g=1$. The signed carries add up without returning to a previous
sum, as required by the [drift test](ErrorPair.md). The common
divisor $H_i$ is one.

This limits any attempt to force a failure just by extending the
window. On paper take a large start $N$, initial numerator $U=N$,
increment one and length $L=\lfloor 2^N/(4N)\rfloor$. The grid
requires $4^L\prod_{j=0}^L (N+j)\le A_N$ and $4(N+L)\le A_N$.
Both hold eventually since $N+L<2^N$ and
$2L+N(L+1)<2^N$. Every interior triple passes, with
$1\le b_i/A_i\le1+4/N$. Thus even windows this long can support
positive drift, exact cancellation and compatible reconstruction.

One can place these finite blocks at disjoint increasing starts with
at least two unused positions between blocks, filling the remaining
positions by $A_i$. This gives one sequence satisfying the required
limit with unbounded runs of successes. Every intervening exact
square pair fails for sufficiently large $i$, since $F=1-b$ and
$|b^2 c-Fm|\ge b^2-(b-1)m>m/2$ for the allowed nonzero carries.
The resulting series is irrational. A rational example would need
compatibility through every join eventually. This construction and
its asymptotic length estimate are paper arguments.

## Replay and related work

Run `python3 gap_decode.py` and `python3 -m unittest test_gap_decode`
from this directory. The [full regression commands](Mass.md) include
the new Lean and Python checks.

| Restarted seed census | Count |
| --- | ---: |
| Windows | 31,922 |
| Consecutive pairs | 28,789 |
| Earlier pair witnesses | 3,574 |
| Signed hits | 435 |
| Signed hits with negative carry | 129 |
| Signed hits with cancellation greater than one | 82 |
| Signed hits recovering the original tail | 426 |
| Consecutive triples | 13,478 |
| Earlier passing triples | 499 |
| Two signed hits | 78 |
| Linked hits recovering the original tails | 78 |

All six alternative scales were at terminal observations and supplied
no additional pairs. The nine incorrect single recoveries illustrate
that the seed can fall outside the asymptotic bounds. The index cap
is especially restrictive at early offsets. The counts measure
finite filtering, with no inference about the frequency of late failures.

The tests independently enumerate reduced fractions at small sizes.
They include a negative carry with cancellation three, a half tie,
an exact remainder, and two individually valid hits that fail to
link. The periodic controls from the previous round fail the signed
pair test at indices 4 through 9. Clean windows with 3, 5 and 8
triples pass even after attaching the actual dyadic prefix. The
resulting rational total varies between windows. Incrementing the
last input of any of these triples by one breaks acceptance.

[Koizumi's pseudo-greedy dynamics](https://math.colgate.edu/~integers/aa28/aa28.pdf)
motivate the local state. The signed decoder uses the ordinary
[Legendre convergent criterion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/DiophantineApproximation/Basic.html#Real.exists_rat_eq_convergent).
The [related 243 proof proposal](https://github.com/lefttosolve2/open-math-agents/pull/313923)
uses a Sylvester telescoping inequality. Its one-sided recurrence
requires nonpositive gaps. [The sign argument](Loss.md) shows that
a rational orbit here must have arbitrarily late positive gaps.
That inequality therefore cannot exclude the remaining orbit.
