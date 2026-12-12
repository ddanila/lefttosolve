# A245340 · A square-root bound for gaps

Write $b_n$ for [A125717](https://oeis.org/A125717), starting at $b_0=0$.
For $n\ge1$, take the least unused nonnegative integer congruent to
$b_{n-1}$ modulo $n$. The [A245340 conjecture](https://oeis.org/A245340)
asks whether every nonnegative integer appears.

The following paper argument sharpens the quotient estimate in
@wzwzwz9394's [desk note 2413903](https://lefttosolve.com/p/oeis-a245340).
The key is to apply the intersection count a second time, once there are
enough supporting indices to average over **all** pairs of moduli.

**Claim.** Write $b_n=nq_n+r_n$ with $0\le r_n<n$. Then
$q_n=O(\sqrt n)$. For every sufficiently large integer $X$, a term in
$[X,X+O(\sqrt X)]$ occurs by index $18X$.

## Growing a set of supporting indices

Take a record $Q=q_n=\max_{1\le i\le n}q_i$. We may assume $Q\ge 8$
and $n\le Q^2$, since smaller records already satisfy the claimed bound.
Every progression
$$P_i=\{b_i-ui:0\le u\le q_i\}$$
is contained in the first $i+1$ terms by minimality at step $i$.
For $i\le n$, we have $b_i<(Q+1)i$.

Put $s=\lfloor Q/4\rfloor$. For a set $I$ of $M$ indices $i\le n$
with $b_i\ge Qn/2$, we have $i>n/3$ and $q_i\ge s$. Use just
$B_i=\{b_i-ui:0\le u\le s\}$. Two distinct points in $B_i\cap B_j$
differ by a positive multiple of $ij/\gcd(i,j)$ in absolute value. Their span is at most $sn$, so
$$|B_i\cap B_j|\le 1+9Q\gcd(i,j)/n.$$
This also holds for $i=j$. Cauchy–Schwarz on the multiplicities gives
$$
\left|\bigcup_{i\in I} B_i\right|
\ge \frac{M^2 Q^2/16}
{M^2+(9Q/n)\sum_{i,j\in I}\gcd(i,j)}. \tag{1}
$$

First take the indices of the $s+1$ distinct values $b_n-un$ for
$0\le u\le s$. They exist by the progression property, and all their
values are at least $3Qn/4$. For each such $i$,
$$
\sum_{j\in I}\gcd(i,j)\le\sum_{d\mid i} d\lfloor n/d\rfloor
\le n\tau(i)\ll n^{9/8}.
$$
For the last inequality, $e+1\le 2^e\le p^{e/8}$ for primes $p\ge256$,
and each of the finitely many smaller primes contributes at most the
finite supremum of $(e+1)p^{-e/8}$ over $e\ge0$.

Since $M>Q/4$, (1) now supplies $\gg Q^2/n^{1/8}$ distinct values.
They are all at least $3Qn/4-sn\ge Qn/2$, so their indices form a
new admissible set $I'$ of size $M'\gg Q^2/n^{1/8}$.

## Averaging the second count

For the second application of (1), sum over the full square of indices.
$$
\sum_{i,j\in I'}\gcd(i,j)\le
\sum_{d\le n}d\lfloor n/d\rfloor^2\le n^2(1+\log n).
$$
The second term in the denominator of (1), divided by $M'^2$, is
$$
\ll \frac{Qn(1+\log n)n^{1/4}}{Q^4}
\le \frac{1+\log n}{n^{1/4}}=O(1).
$$
Thus the second union has $\gg Q^2$ elements, all among $b_0,\ldots,b_n$.
This proves the claim for records, hence for every index by taking the
maximum so far.

## Returning to the residues

We have $r_{n+1}=(r_n-q_n)\bmod(n+1)$. Since $q_n+1$ distinct terms occur in $P_n$, we have $q_n\le n$, so a wrap adds exactly $n+1$. Two consecutive quotients cannot
both vanish, since that would repeat a term. Therefore in $[N,3N)$
there must be an index with $r_n<q_n$. Otherwise the total decrease is
at least $N$, greater than $r_N$.

Take such an index in $[2X,6X)$. Immediately after it the residue is
$n+1+r_n-q_n\ge 2X-O(\sqrt X)>X$ for large $X$. By the next wrap,
which occurs before $18X$, the residue has dropped below $X$, since the
quotient at that wrap is $O(\sqrt X)$. The last step across $X$ on this
descent has size $O(\sqrt X)$. Its starting residue belongs to the used
set by the progression property, proving the interval assertion.

This does not prove surjectivity. For a permanently missed $m$ the
descent must repeatedly jump strictly over $m$ once it gets that low.
The bound above permits this, and a wrap itself can also bypass $m$.
A new argument must control the landing positions.
