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

## Descent on prime factors

[Descent.lean](Descent.lean) proves that the induction step above suffices
for connectivity. For a prime $p>3$, seek an odd multiplier $m$ such
that $pm$ is fibbinary and every prime dividing $m$ is smaller than $p$.
If $mL=R$, then $pR=(pm)L$. In the other case $mL=3R$, so
$p(9R)=3(pm)L$. This covers both residue classes with the same induction.

Three infinite families have Lean-checked witnesses, without requiring
primality.

* For $p=2^k-1$ with odd $k>1$, take $m=(2^k+1)/3$.
  The product is a base-four repunit.
* For $p=2^{k+1}+3$ with $k≥5$, take $m=2^k+3$. The binary blocks
  of the product are $1,9,9$ at offsets $2k+1,k,0$. The lemma
  `near_power` also handles offsets $c$ with fibbinary $3c$ and $c^2$
  when the blocks are sufficiently far apart.
* Put $b=2^r$ for $r≥2$, $B=2b$, $X=B^{n+1}$ and $p=X+1-b$.
  Take $m=(X-1)/(B-1)$ and $t=(m-1)/B$. Then
  $pm=b(2Xt+m)+1$. The repunits $t,m$ fit without adjacent ones.
  This includes $p=2^{24}-3$ with $m=2396745$.

The [finite scan](descent.cpp) found $m<p$ for all 1,270,605 primes
from 5 through 20,000,000. The largest least multiplier was 2,396,745
at 16,777,213. This is computational evidence only. Requiring $m<p$
for every odd integer above 3 would fail at 35, although $35·75=2625$
is fibbinary and the factors of 75 are small enough.

Run `bash problems/a269363/check.sh` from the repository root with the
cached Lean toolchain and mathlib. Set `OMA_UPSTREAM` to an upstream
checkout containing the statement and R2 if the lint checkout is absent.
The imported upstream statement contains its placeholder. The script
audits the descent and carry theorems separately and runs both C++ scans.

## Binary carry criterion

[Carry.lean](Carry.lean) gives a different sufficient condition for the static graph. It puts no smoothness or size restriction on the cofactor. For each q ≡ 1 modulo 4 in a band

    3·2^k ≤ 2q < 4·2^k

ask whether q is a quotient of two odd fibbinary numbers. If this holds throughout these bands, the graph is connected.

To see why these bands suffice, take an odd prime p and set n = p or 3p so that n ≡ 1 modulo 4. Write 2^k ≤ n < 2^(k+1). The normalized mantissa n/2^k lies in [1,2). If it is at least 3/2, take q = n. In [6/5,3/2), take q = 5n. In [1,6/5), take q = 25n. In each case q is in a band above. A quotient q = R/L gives a product identity for p because 5 is fibbinary and the factor 3 in n can be moved to the other side using 9. Use two factors of 5 for 25.

The direct quotient test cannot hold for all q. If a positive fibbinary word begins at bit j then its value is strictly less than (4/3)·2^j, by comparison with an alternating word. Consequently no direct quotient lies in [(4/3)·2^k,(3/2)·2^k]. For example, 45 is in this gap.

### The finite graph for each q

After the forced low bits 01 on both sides, the carry is ⌊q/4⌋ and both preceding bits are zero. A state (c,i,j) records the carry and the preceding input and output bits. From a state choose bits a,b with i+a ≤ 1 and j+b ≤ 1, and solve

    c + qa = b + 2r.

Move to (r,a,b). There are at most 4q states since 0 ≤ c < q is invariant. Stop at any state with carry zero. The Lean theorem `quotient` proves equivalence in both directions. Reading a path builds two finite words. Conversely, peeling one bit at a time from the two words yields a path, by induction on the remaining output.

[The exact search](carries.cpp) visited the finite graph for all 524,287 eligible q through 4,194,304. Every search reached zero. The largest search enqueued 75,226 states at q = 3,932,161. The default check stops at 262,144. To reproduce the longer run use `CARRY_LIMIT=4194304 bash problems/a269363/check.sh`.

These checks leave the universal assertion `UpperTest` open. A counterexample to the test would only invalidate this sufficient condition. The original graph also allows products of several fibbinary numbers on both sides.

### The first odd multiplier in each band

Lean proves `edge` without any finite cutoff. Put X = 2^k with k ≥ 2 and q = 3X+1. For even k set c = 1, and for odd k set c = 5. Then a = (X−c)/3 is odd and fibbinary. Indeed, the starting cases k = 2 and k = 3 both give a = 1. Replacing X by 4X replaces a by X+a, with a separating zero since 2a < X.

* For even k take L = X+a. Then qL = 4X²+a.
* For odd k take L = 4X+X+a. Then qL = 16X²+a.

All the added powers are separated from earlier bits. This supplies an explicit path at the first odd integer above each lower boundary. The argument does not require the multiplier to be prime.
