# Erdős 263(i) — cycles of overlapping rise windows

For the [reduced orbit](Fixed.md) of a putative rational counterexample,
the [constant-run conclusion](Words.md) holds through $J=1,002,000$
by a finite computation with a paper proof. This strengthens the earlier
seven-rise calculation. The conclusion means that **each fixed length**
is forced in sufficiently late intervals with sufficiently large net
gain and all upward jumps at most $J$. Neither the length of the interval
nor the common rise is prescribed. The unrestricted conjecture remains open.

## Arithmetic at any scale

A [live sequence](Overlap.md) is indexed in reverse chronological order.
[Transition.lean](Transition.lean) proves that all its entries are
$f x_i^2$ for a common positive squarefree integer $f$. In this note
$a,b,c$ are the **roots** of the normalized rises in chronological order.
The second backward equation has discriminants
$$
 D_\pm=b^4\pm4(a^2+b^2)bc.
$$
At least one must be an integer square. This includes zero.
The negative case for $D_-$ uses [reflection](Reflection.lean).
If both discriminants are positive nonsquares, choose large primes
each witnessing one nonsquare. Unless one already witnesses both,
their product has Jacobi symbol $-1$ for each numerator. Dirichlet in
that residue class modulo $4D_+D_-$ supplies arbitrarily large prime
witnesses. Scaling multiplies the discriminants by $f^2$ and preserves
the obstruction. This is the two-element case of the
[Filaseta–Richman criterion](https://portal.mardi4nfdi.de/wiki/Sets_which_contain_a_quadratic_residue_modulo_%5C%28p%5C%29_for_almost_all_%5C%28p%5C%29).
The Lean proof uses reciprocity and Dirichlet directly.

When $b\le4c$, the strict positivity of $a$ makes $D_-<0$.
Writing $D_+=r^2$ gives
$$
 (a^2+b^2)b(b+4c)=r^2+(ab)^2.
$$
Multiplying by $a^2+b^2$ once more and cancelling its square in
the prime valuations proves that $b(b+4c)$ is a sum of two squares.
Thus **any** prime $p\equiv3\pmod4$ with odd valuation in this
product excludes the pair for every preceding rise. For example
the root pair $(3,1)$ gives 21, ruling out a ninefold drop at any
scale. The root pair $(2,1)$ recovers the fourfold exclusion.
The norm test is necessary only. For $(a,b,c)=(2,4,1)$ one
discriminant is 576, so this triple passes. At cap 16 the earlier
triple $(x,2,4)$ has positive discriminant $144+32x^2$, a nonsquare
for each $x=1,2,3,4$.

## Graph proof and the first obstruction

For $K=\lfloor\sqrt J\rfloor$, draw a directed edge
$(a,b)\to(b,c)$ for every passing triple on roots $1$ through $K$.
Remove the self-loops $(a,a,a)$ when checking for cycles. A rank
strictly increasing on all other edges decreases in reverse time.
On an infinite live word it attains a minimum, after which all
triples must be constant. This contradicts avoidance of a prescribed
finite run, even for an aperiodic word. [Cycles.lean](Cycles.lean)
combines this argument with compactness and the CRT corridor.

For $K=71$ no changing cycle exists. At 72 the periodic list of roots
$$
 9,2,6,6,18,4,12,12,36,8,24,24,72
$$
passes every triple test, including across the join. It disproves a
universal rank on these pair states with just the two discriminant
conditions. It does not give a live word.

In a finite graph every infinite reverse path eventually stays inside
one strongly connected component. Keep the edges internal to such
components and **restore all constant loops**. Join triples on their
shared pair to obtain the candidate quadruples. These include long
constant stretches on either side of a change.

For a changing quadruple, square the entries and divide by their
common gcd. Starting at the negative final rise, solve the monic
quadratics of [the ancestor tree](Ancestors.md) over the integers.
Whenever a discriminant is a nonsquare, record it and stop that
branch. If any branch reaches full depth, retain the window.
Otherwise seek an odd prime where all recorded discriminants are
nonsquares. In the absence of a witness, retain the window.

This certificate is sufficient because every earlier square split
reduces to at most the two known roots modulo an odd prime, including
the repeated-root case. At a recorded failure no modular child exists.
A witness $p$ gives infinitely many such primes by Dirichlet in the
class of $p$ modulo four times the product of the absolute recorded
discriminants. The class is coprime to this modulus. Quadratic
reciprocity preserves every required sign. Avoiding the finitely many
prime factors of the scale and the nonterminal heights transfers
the certificate to the original word. This argument needs no
general Chebotarev formalization.

Now use vertices $(a,b,c)$ with the surviving quadruples as edges.
Removing constant loops again leaves no directed cycle in the
verified range. This proves eventual constancy on any putative
infinite live path, hence finite exclusion by compactness.

## Reproduction and checks

[Triples.cpp](Triples.cpp) enumerates changing triples with corrected
integer square-root comparisons. [cycles.py](cycles.py) reconstructs
the entire list independently with modular sieves and integer square
roots. It checks every rejected quadruple by forward evaluation over
the certificate field. A second graph calculation deletes sources
and sinks iteratively instead of using component labels.

```sh
g++ -O3 -std=c++17 -Wall -Wextra Triples.cpp -o /tmp/triples
/tmp/triples 1000 | python3 cycles.py 2>/tmp/quad-certificates
python3 -m unittest test_cycles
```

Each certificate row gives the four primitive rises and one witness
prime. Counts in the table omit purely constant edges. Components
count only those containing a changing cycle. Certificates count
distinct primitive windows, while surviving quadruples count all scales.

| K | Triples | Components | Internal triples | Certificates | Max prime | Quadruples left | Recurrent quadruples |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 67 | 0 | 0 | 0 | 0 | 0 | 0 |
| 50 | 861 | 0 | 0 | 0 | 0 | 0 | 0 |
| 71 | 1,468 | 0 | 0 | 0 | 0 | 0 | 0 |
| 72 | 1,585 | 1 | 24 | 17 | 167 | 0 | 0 |
| 100 | 2,727 | 1 | 24 | 17 | 167 | 0 | 0 |
| 200 | 8,140 | 1 | 43 | 18 | 167 | 0 | 0 |
| 500 | 33,228 | 4 | 123 | 38 | 167 | 0 | 0 |
| 750 | 61,003 | 4 | 204 | 54 | 167 | 4 | 0 |
| 1,000 | 93,042 | 6 | 320 | 75 | 167 | 7 | 0 |

## Formal range and consequences for large jumps

The Lean kernel checks all $24^3$ triples against a table of pair
ranks, stored as base-32 digits. The test regenerates the proposed
ranks from longest incoming paths. Lean checks the inequalities from
the definitions, independently of the generator. This gives
$J\le 25^2-1=624$ for the constant-run theorem and the two-way
alternative. The larger component search and its four-rise certificates
are outside Lean.

For a fixed $J$ write
$$
 M_i=\begin{cases}
 (u_{i+1}-u_i)/u_i & u_{i+1}>u_i+J,\\
 0 & \text{otherwise}.
 \end{cases}
$$
Suppose $\sum_i M_i<\infty$. Individual jumps may be unbounded.

* [Clearance.lean](Clearance.lean) bounds the total positive variation
  $V$ on every sufficiently late interval $[m,n]$ by
  $u_m+2J(n-m)$. Indeed $u_i\le u_m+V$ there and the tail mass is
  at most $1/2$. This gives $V\le J(n-m)+(u_m+V)/2$.
  If $m$ is a future minimum of $u$ and the primes of a finite set
  $S$ divide $v_m$ and are absent from $v_n$, the
  [repayment inequality](Repayment.md) implies
  $u_m\sum_{p\in S}p^2\le 2u_m+4J(n-m)$. These estimates have no
  restriction on $J$. For $J\le624$ every finite set of primes above
  $J$ is simultaneously absent arbitrarily late, by using length zero
  in the merger alternative.
* [LocalBlocks.lean](LocalBlocks.lean) strengthens recurrence for
  $J\le624$. Fix $L$, a finite set of good primes above $J$ and a
  positive exponent. Let $Q$ be their product raised to this exponent.
  Every sufficiently late $[m,n]$ with $u_n>6u_m/5$ contains an index
  $m+L+1\le j<n$ satisfying $Q\mid u_j$ and
  $Q\mid b_{j-k}-1$ for $1\le k\le L$.
* For every **fixed** prime $p>J$ with $J\le624$, sufficiently late
  future minima $m$ of the product $uU$ satisfy $p\nmid v_m$.
  [FirstGain263.crossing](FirstGain.lean) provides a clean interval
  starting there with the required gain. Take $L=0$ and $Q=p$.
  A prime present at the start would persist to the hit, contradicting
  coprimality. The starting threshold can depend on the prime.

For the local argument let $C$ be the constant-run gain bound for
the chosen conditions. In a window avoiding the required hit, every
subinterval with jumps at most $J$ gains at most $C$. Take $u_m>20C$
and tail mass below $1/(40(C+1))$. Induct through the window, charging
each large jump and its preceding capped interval together. While
$u_i\le2u_m$, a jump $D\ge1$ absorbs the additive charge since
$D+C\le(C+1)D\le2u_m(C+1)M_i$. The resulting bound at any index
is at most $u_m+C+2u_m(C+1)\sum_{i\ge m}M_i<6u_m/5$,
which maintains the induction and contradicts the gain.

The remaining problems are to control all normalized alphabets,
exclude the divergent-mass alternative and turn the recurrence and
repayment bounds into a contradiction in the summable case.
No uniform estimate for a growing set of primes follows here.
