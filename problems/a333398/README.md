# A333398 · A finite deadline for the next missing step

The [A333398 positions](https://oeis.org/A333398) are partial sums of
[the A333400 steps](https://oeis.org/A333400). The greedy walk starts at
zero and takes the first unused nonzero displacement in order
−1, 1, −2, 2, … that reaches an unvisited position.

The [merged A333400 argument](https://github.com/lefttosolve2/open-math-agents/blob/7b7da81fbfa3850412ed1d5ae24dc2c9a9d97d3a/proofs/oeis-a333400.lean)
proves that every step occurs. [Deadline.lean](Deadline.lean) gives a
quantitative version for arbitrary walks satisfying the corresponding
greedy and injectivity conditions. It allows either tie order.
The formal statement is independent of the upstream list implementation.

Number the positions from zero and write $v_i=P_{i+1}-P_i$. At time
$M$ let the visited interval have endpoints $L,U$ and width
$W=U-L+1$. Let the first unused nonzero move have magnitude $d$.
Reflect the walk and the priority order if needed so this move is positive.

**The move occurs at some index $i\le W+2(W+2)d^2$.**
The bound uses the absolute index, so the remaining wait is at most
this bound minus $M$ transitions before the move.

## Counting argument

Suppose the move stays unused through index $n-1$. Every position
outside the initial interval among $P_0,\ldots,P_{n-1}$ has an
earlier position exactly $d$ higher. Otherwise the move would have
been legal and no cheaper unused move remained. In particular no
position exceeds $U$.

A move $-kd$ with $k\ge2$ ending before index $n$ must start in
$[L,U]$. If it started below $L$, following the earlier positions
from its endpoint for $k$ hops would recover the starting value at
least $k$ indices earlier, contradicting injectivity. There are at most
$W$ such starting positions, so some $k$ between 2 and $W+2$ has
$-kd$ absent through move $n-2$.

At each strict record low, $-kd$ is available and lands below the
record. The actual next move therefore has magnitude at most $kd$.
There are at most $2kd$ distinct such moves. Each new record below
$L$ lowers the minimum by at most $d$ by the earlier-position rule.
Consequently all $n$ positions lie between $L-2kd^2$ and $U$, giving
$n\le W+2(W+2)d^2$. Applying this with one more position proves the deadline.

## Checks and limitation

Lean checked `GreedyWalk.waiting` with propext, Classical.choice and
Quot.sound. To reproduce the numerical check, download the
[10,000 published positions](https://oeis.org/A333398/b333398.txt)
and run `scripts/capped.sh python3 problems/a333398/check.py PATH`.
The walk matched every entry and the first missing step changed 4508
times, counting initialization. At that cutoff the first unused step
was 4998 and the smallest unvisited positive position was 3.

The bound controls available displacements. Visiting a fixed position
requires the right displacement at the right starting point. That
synchronization remains unresolved.
