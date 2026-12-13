# A255833 and the greedy sequence A166133

The [conjecture](https://oeis.org/A255833) asks whether [A166133](https://oeis.org/A166133)
permutes the positive integers. The [reduction](../../reductions/oeis-a255833.R2.lean)
and [finite lemma](../../proofs/oeis-a255833.R2.H1.lean) leave one open condition, H2.
For every $B$, some prefix through position $k+3$ with $k\ge B$ must contain
no zero and include a term with at least $B$ prime factors counted with multiplicity.
The no-zero requirement matters because the formal recurrence can continue after a stall.
Conversely a permutation visits $2^B$ and never stalls.

## Two-step bound

Fix $m>0$ and put $T=m(m+3)+1$. If a positive term in the prefix has at least
$m(m+4)+T(T+4)$ prime factors, then $m$ appears by position $k+5$.

* For any modulus $q>0$, among $q(q+4)$ factors coprime to $q$, take
  $q+4$ prefix products with equal residue. Divide by the first and skip
  the second. The remaining $q+2$ distinct quotients exceed two and are
  congruent to one modulo $q$.
* Divisor closure puts those quotients in the prefix. If $q$ stays missing
  for one more step, their successors must be distinct positive numbers
  at most $q$, which is impossible.
* Apply this with $q=m$ to factors not dividing $m$. If there are too
  few, at least $T(T+4)$ factors divide $m$. They are coprime to each
  $q=mj+1$ for $2\le j\le m+3$. All these $m+2$ values appear within
  one step, forcing $m$ within the next.

This sharpens the forcing argument in the related A256557 R1. See the
Lean headers for attribution. A possible next step is to assume a missing
$m$ and rule out an infinite run with uniformly bounded factor counts.
Finite stalls must also be excluded.
