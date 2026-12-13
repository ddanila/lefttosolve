# A386311 and A352743 have the same first failure

[FirstFailure.lean](FirstFailure.lean) treats the smallest-prime variant in
the [A386311 comment](https://oeis.org/A386311) and the product in
[A352743](https://oeis.org/A352743). Write $P_m$ for the prime at zero-based
index $m$ and $B_m$ for the rational product of the first $m$ ratios, so
$P_0=2$ and $B_0=1$.

## Finite prefixes

The theorem `prefixes` proves that the following tests agree for every cutoff $n$.

* The greedy first components equal $P_m$ for all $m\le n$.
* Both components equal $(P_m,B_m)$ for all $m\le n$.
* Each $B_m$ for $m\le n$ is integral.

Thus the first nonintegral product would give the first incorrect greedy
prime at that very index. The proof covers an empty candidate set, whose
natural-number infimum is zero. The theorem `equivalent` relates the exact
two upstream conjectures without assuming either.

## One divisibility test per step

For primes $p<q$ and an integer state $b>0$, the gap $q-p$ is coprime
to $p$. Subtracting $b(q-p)$ from $b(q+p)$ therefore gives

$$q-p\mid b(q+p) \quad\Longleftrightarrow\quad q-p\mid 2b.$$

The theorem `criterion` proves the original conjecture equivalent to

$$P_{m+1}-P_m\mid 2|\operatorname{num}(B_m)|\qquad\text{for all }m.$$

Here the numerator is taken in lowest terms. This test makes sense for
every rational prefix. Induction establishes integrality before using
the numerator as the state. **Proving the test uniformly remains open.**
[PR #255543](https://github.com/lefttosolve2/open-math-agents/pull/255543)
uses cumulative prime valuations and supplied the indexing for this work.

## Largest reciprocal integer

The theorem `candidates` gives every integer $j>b$ for which
$p(j+b)/(j-b)$ is prime. Factor $2b=dt$ into positive integers, retain
$p+d$ prime, and set $j=b+pt$. The theorem `largest` proves that whenever
there is any candidate, the smallest eligible prime produces the largest
such $j$. This holds even away from the conjectured trajectory. At
$p=7,b=3$, for example, the gap to 11 fails the test, while $d=6$ gives
$q=13$ and $j=10$.

Run `bash problems/a386311/check.sh` from the repository root. The script
compiles both upstream statements and audits the five theorems. The two
statement placeholders do not appear in the resulting axiom lists.
