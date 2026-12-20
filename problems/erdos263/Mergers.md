# Erdős 263(i) — forced congruences before a multiple

[Merger.lean](Merger.lean) proves the local prime-power theorem
for any constant positive rise coprime to the selected primes.
It combines the [prime selection](Nonresidue.lean) and
[arbitrary-length runs](Repayment.md#arbitrarily-long-runs) to give
the corresponding necessary condition under an eventual three-unit
cap. The finite census and [larger caps](Words.md) are separate
computational work. The unrestricted conjecture remains open.

## Lean statements and alignment

- `Merger263.supply` provides arbitrarily large good primes for
  each length. `suffix` proves the backward implication and `joint`
  combines finite families.
- `runs` forces arbitrarily late clean runs, with $M\mid u_s+r$
  for any prescribed $M>0$ coprime to 3 and $r$ with $4\mid M,r$.
- `aligned` puts $Q=(\prod_{p\in S}p)^a$ directly at the required
  endpoint. Choose $M=4Q$, $r=0$ modulo 4 and $r=3(L+1)$ modulo
  $Q$. Then $j=s+L+1$ works. This uses $L+2$ steps, independent
  of $Q$. The auxiliary CRT modulus and the start can still grow.
- `necessary` starts with positive inputs, the original dyadic limit
  and a rational sum. It extracts one reduced orbit. Under the
  three-unit cap, for every $L,N$ there is a good prime $p>N$ that
  works for every positive exponent at arbitrarily late positions.

## A sufficient condition for any prescribed length

Fix $L\ge1$. Choose a prime $p\ge5$ with $p>L+1$ such that all

$$
 -k(3k+4),\qquad 1\le k\le L
$$

are quadratic nonresidues modulo $p$. Suppose $p^a\mid u_j$ for
$a\ge1$, and the steps from $j-L-1$ through $j$ inclusive satisfy

$$
 u_{i+1}=u_i+3,\qquad b_i u_i=v_i+u_{i+1},\qquad v_{i+1}=b_i v_i.
$$

Then **every** $b_{j-L},\ldots,b_{j-1}$ is 1 modulo $p^a$.
The outgoing step at $j$ is needed. There is no conclusion here
about $b_j$ itself.

Work modulo $p$ with $s=u/3$ and $w=v/3$. For $s\ne0$,

$$
 w'=w(w+s+1)/s,\qquad w'+1=(w+1)(w+s)/s.
$$

At $j$ we have $s=0$ and $w=-1$ by the numerator equation.
Induct backwards. At $j-k$ we have $s=-k$, so a successor $-1$
requires $w=-1$ or $w=k$. For the latter, the preceding phase
$-k-1$ must have some state $y$ with

$$
 y^2-ky+k(k+1)=0.
$$

Its discriminant is exactly $-k(3k+4)$. Thus the second branch is
impossible. The extra step at the left endpoint ensures this test is
available even at $k=L$.

For the lift put $z=v+3$. Exactly over the integers,

$$
 z=u(b-1),\qquad uz'=z(u-3+z).
$$

At $j$, $p^a\mid z_j$. For $1\le k\le L$ we already know
$z_{j-k}\equiv0\pmod p$. Both $u$ and $u-3+z$ are units modulo $p$
since they reduce to $-3k$ and $-3(k+1)$. The same divisibility
therefore propagates backwards, and $p^a\mid b-1$.

### Why there are infinitely many such primes

Take $M=8\operatorname{lcm}(1,\ldots,3L+4)$.
[Dirichlet's theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html)
supplies arbitrarily large primes $p\equiv-1\pmod M$.
By [quadratic reciprocity](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math261C_2014S/2014_05_05_James_QuadraticReciprocity.pdf),
each odd prime $r\le3L+4$ has $(r/p)=1$. Indeed the sign from
$p\equiv3\pmod4$ cancels $(-1/r)$. Also $(2/p)=1$ and
$(-1/p)=-1$. This gives all the required nonresidues at once.
The progression is only a sufficient construction. For example
$p=31$ passes the eight tests without meeting this large modulus.

## Searching for later mergers

[Juul's study of image sizes](https://arxiv.org/abs/1706.07458)
motivates counting reachable states. Its estimates for iterates of
a fixed rational map do not directly apply to the changing maps here.

Start at $s=1$ with every nonzero $w$. Propagate the set of images
at each phase, dropping zero since it can never reach $-1$. At phase
$i=2,\ldots,p-1$, record whether $-i$ is still reachable. This
state enters $-1$ in one step and stays there up to phase zero.
At $i=1$ the two preimages coincide. If the last recorded phase is
$h$ (or zero if none), every path ending correctly has $w=-1$
and $b=1$ on the final $p-1-h$ nonzero phases. The witnessed branch
at $h>0$ proves optimality within this finite model.

| Prime | Forced final steps modulo the prime |
|---|---|
| 7 | 1 |
| 17 | 12 |
| 19 | 18 |
| 31 | 11 |
| 103 | 90 |
| 941 | 809 |

Among all 9,590 primes from 5 through 100,000, only 19 forced every
nonzero phase. Every prime tested forced at least one final step.
Neither observation is asserted beyond the search. The lift above
applies to the forced suffix up to length $p-2$ even if the simple
discriminant test fails, provided the run includes the full cycle
from $s=1$ through the outgoing step at zero.

## Combining the constraints

There are 109 primes below 1,000 with a forced suffix of length
at least 100. Their product $Q$ has 294 decimal digits. For any
fixed $a\ge1$, a sufficiently long clean run contains an interior
index $j$ with $Q^a\mid u_j$, by invertibility of 3 modulo $Q^a$.
For instance $Q^a+1000$ steps suffice, allowing the first 1,000 for
all the preceding cycles. The previous 100 inputs are then all 1
modulo $Q^a$. More generally any finite collection of primes from the
Dirichlet construction gives the analogous conclusion for length $L$.

The quantifier order matters. We choose the modulus and then require
a sufficiently long run. No bound puts the start of that run early
enough to make the modulus exceed the inputs. Arbitrarily long
residue blocks alone cannot contradict dyadic asymptotics. Rounding
each reference value to 1 modulo a fixed modulus has bounded error.
The remaining issue is compatibility across runs of one rational orbit.

[Cinna Davis's spacing theorem](https://itsdavis.com/solved-conjectures/results/erdos-263-dyadic/spacing/)
would help if one could convert these congruences into sufficiently
small **absolute** errors at nearby indices. No such conversion is
known here. The [Bell–Ghioca–Tucker orbit theorem](https://arxiv.org/abs/1401.6659)
concerns visits of a single rational self-map orbit to a fixed
subvariety. A changing reduction factor and a modular target prevent
a direct application to the full sequence.

## Limits of backward propagation

For $G_j=\prod_{i<j}g_i$ and $B_j=\prod_{i<j} b_i$, the exact
identity $G_j v_j=B_j v_0$ transports an aligned residue
$v_j\equiv-d\pmod Q$ to $B_j v_0\equiv-dG_j\pmod Q$.
One must retain $G_j$. When a prime in $Q$ occurs on both sides,
cancelling it reduces the precision. Even when $G_j$ is a unit the
prefix product varies with $j$. This fails to pin a fixed initial
denominator independently of the intervening inputs. The prime-loss
bound in [Repayment.lean](Repayment.lean) controls required time
from below, with no matching upper bound.

The grid controls in [test_mergers.py](test_mergers.py) realize 21
six-step dyadic windows for $1\le d\le7$ and moduli $31^2,31^3,31^4$.
They use different rational seeds. All pass the clean equations
and the congruence on the four inputs before the aligned endpoint.
This rules out a contradiction from these finite conditions alone.

## Replay

The compiled search agrees with Python at every prime through 10,000.
Of the 9,590 primes tested, 9,490 force at least 100 final steps.
The longest suffix has length 97,638 at 99,719. These are counts of
forced steps in the finite model, not observed runs of an infinite orbit.

```sh
g++ -std=c++17 -O3 -Wall -Wextra mergers.cpp -o /tmp/mergers263
/tmp/mergers263 > /tmp/mergers263.txt
python3 - <<'PYTHON'
from mergers import primes, suffix
data = dict(tuple(map(int, row.split())) for row in open('/tmp/mergers263.txt'))
assert list(data) == primes(100000)
assert all(data[p] == suffix(p) for p in primes(10000))
assert min(data.values()) == 1
assert [p for p, t in data.items() if t == p-1] == [19]
assert max(data.items(), key=lambda pair: pair[1]) == (99719, 97638)
assert sum(t >= 100 for t in data.values()) == 9490
PYTHON
```

From this directory run `python3 mergers.py` and
`python3 -m unittest test_mergers`. The latter compares the forward
search with independent backward enumeration through 300, checks
the discriminant test by direct substitution, and tests both the
prime-power lift and its excluded endpoint.
