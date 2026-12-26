# A343087 and primes just above a product of distinct primes

For each $n\ge1$, [OEIS A343087](https://oeis.org/A343087)
asks about the least prime $q$ such that $q-1$ has $2^n$ positive
divisors. Does this prime also minimize $m\ge2$ under the condition
$\tau(m-1)=\tau(m)^n$?

The [factorial bound](https://github.com/lefttosolve2/open-math-agents/blob/ef1d15ca92132f65a7caada23311e71ae78545d9/reductions/oeis-a343087.R1.H2.R1.lean)
reduces the comparison with composites in a finite range to finding
one such prime with $q-1<(2n+1)!$. The
[parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/ef1d15ca92132f65a7caada23311e71ae78545d9/reductions/oeis-a343087.R1.H2.R1.H1.R1.lean)
by @justinehler supplies the construction and proves indices 4 through
21. Its Lean hypotheses start at 22.

## Checking the witnesses

Form a list $L$ of the first $n-1$ primes and a larger prime $r$.
Write $P(L)$ for its product. Set $q=P(L)+1$. As the list has no
repetitions, $\tau(P(L))=2^n$. The checker compares the product to
the factorial directly.

Split the list after the first $j$ primes into $S$ and $T$ so that
$q<P(T)^2$. Given a base $a$, check $a^{q-1}\equiv1\pmod q$ and,
for every $p$ in $T$, check
$\gcd(a^{(q-1)/p}-1,q)=1$. By Pocklington's criterion these tests
prove $q$ prime.

To share the work, start with $x=a^{P(S)}\bmod q$. When a list is split
into two halves $A,B$, pass $x^{P(B)}\bmod q$ to $A$ and
$x^{P(A)}\bmod q$ to $B$. Each leaf $p$ receives the residue for
$(q-1)/p$. The Lean lemma `tree_sound` verifies this by induction.
The table contains only $r,j,a$ for each index. Lean checks the small
primes, all residues, the divisor count and both size inequalities.

## Indices 22 through 256

The [proof](../../proofs/oeis-a343087.R1.H2.R1.H1.R1.H1.lean)
covers 235 indices and 14,144 leaf tests. For example, at $n=256$
the first 255 primes end at 1,613. Append 3,257 and use $j=144$
and $a=2$. This gives a 690-digit prime.

On December 26 the official lint and checker accepted the file in
185.95 seconds with a 2.9 GiB peak. The inputs matched
[main at 5e806eb8e165](https://github.com/lefttosolve2/open-math-agents/tree/5e806eb8e1651813f9aadc5812b15db937e2984b).
[Receipt #149199](https://lefttosolve.com/r/149199) was queued with
the same path, Git blob and SHA-256.
