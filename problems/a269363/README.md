# A prime criterion for the odd-part graph

[OEIS A269363](https://oeis.org/A269363) asks which numbers occur in a
greedy sequence. [Reduction R2](https://github.com/lefttosolve2/open-math-agents/pull/163224)
separates static connectivity from recurrence in the sequence. This work
concerns connectivity only.

Let $F$ consist of the odd numbers with no adjacent ones in binary.
Every member is 1 modulo 4. Write $M$ for the products of finitely many
members of $F$, including the empty product.

The [reduction](../../reductions/oeis-a269363.R2.H1.R1.lean) and
[common-neighbor proof](../../proofs/oeis-a269363.R2.H1.R1.H1.lean)
together establish the following equivalence. The graph on numbers 3
modulo 4 with edges given by products in $F$ is connected if and only if
every odd prime $p$ admits $L,R$ in $M$ with $pL=R$ or $pL=3R$.

For example, $13\cdot5=65$ and $31\cdot33=3\cdot341$. The latter gives
the path $31,11,3$ directly since $341$ and $33$ belong to $F$.

## Why this works

* Given a vertex $u$ and $a$ in $F$, choose $2^k>2a$ congruent to 1
  modulo $u$. Put $S=\sum_{i=0}^{u-1}2^{ki}$. Then $z=S/u$ is integral
  and 3 modulo 4. The products $uz=S$ and $(ua)z=aS$ have separated
  copies of the digits of 1 and $a$, respectively. This connects $u$
  to $ua$ through $z$.
* Multiply the prime identities, absorbing pairs of factors of 3 into
  $M$ since $9$ belongs to $F$. For a vertex $u$, residues force
  $uL=3R$. The two walks from $u$ and 3 meet there.
* Conversely, along a path from 3 maintain $xL=3R$. On an edge from
  $x$ to $y$ use $y(9R)=3(xyL)$. Apply this to $p$ or $3p$ according
  to the residue of $p$ and cancel 3 in the latter case.

**Open work.** Prove the prime identities uniformly. One sufficient
induction step for $p>3$ is to find a member of $F$ equal to $pm$ with all prime
factors of $m$ smaller than $p$. Substitution of the earlier identities
and the factor $9$ then gives the required quotient. The repunit
construction alone gives no such control over the prime factors.
R2's separate recurrence hypothesis also remains open.
