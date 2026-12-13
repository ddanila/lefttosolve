# A373623 · Linear waiting time for even numbers

In [Shannon's sequence](https://oeis.org/A373623), the target is the
most recent term of parity opposite to the current term. The next term
is the least unused positive integer sharing a factor with the target.
The initial terms are 1, 2, 3. Both parity targets remain greater than
one, so unused multiples always exist.

The [merged even-coverage proof](https://github.com/lefttosolve2/open-math-agents/pull/214331)
settles the first part of [R2](https://github.com/lefttosolve2/open-math-agents/pull/140303).
Desk note #608658 also gives an index bound of order $m\log m$.
The following counting argument removes the logarithmic factor.

**Every prefix of length $N$ contains at least $N/8$ odd terms.
Every even $m\ge4$ appears by index $7(m-2)+1$.**

## Large even terms

Write $O$ for the odd values of a prefix and $h=|O|$. Consider the
set $E$ of even terms $x>6h$ immediately following an even term.
Its controlling target is odd. Choose a common prime divisor $p$
of that target and $x$. Write $x=2pk$. Greediness forces all $k$
numbers $p,3p,\ldots,(2k-1)p$ to belong to $O$.

For each chosen prime retain the largest $k_p$ assigned to it.
The corresponding odd multiples form a set $S_p$ of size $k_p$.
The number of even terms assigned to $p$ is at most $k_p$.
For distinct primes, common members are multiples of $pq$ below
$2pk_p$, whence

$$
3h |S_p\cap S_q| \le qk_q |S_p\cap S_q| \le 2k_p k_q.
$$

Put $A=\sum_p k_p$ and let $d(u)$ count sets containing $u$.
Cauchy–Schwarz and the ordered off-diagonal sum give

$$
3A^2 \le 3h \sum_{u\in O}d(u)^2
\le 3h A + 2A^2.
$$

Thus $|E|\le A\le3h$. [The Lean proof](../../proofs/oeis-a373623.R2.H2.R1.H1.lean) proves this
finite-set result, including the maximum selection and the intersection
bound, from the stated controlling-prime condition. Its only axioms
are propext, Classical.choice and Quot.sound. The same file verifies the index bound against the upstream sequence.
The separate density estimate below is informal.

## Consequences

There are at most $3h$ positive even terms at most $6h$, at most $3h$
larger ones after even terms, and at most $h$ others after odd terms.
Including the odds gives $N\le8h$.

Now suppose the prefix misses an even $m\ge4$. We may take $N\ge3$.
Each odd term except the initial 1 and possibly the last term forces
a distinct successor in $[4,m-1]$, because $m$ is an available
multiple of 2 and the target is even. Thus $h\le m-2$.
All evens above $6(m-2)$ must follow evens, so there are at most
$3h$ of them. Counting the remaining evens and the odds gives
$N\le3(m-2)+3h+h\le7(m-2)$.

The [first 10000 entries](https://oeis.org/A373623/b373623.txt)
were checked against greedy minimality and the bounds. They contain
4720 odd terms. A positive proportion of odd terms does not ensure
that any particular odd prime divides arbitrarily late targets.
That is the outstanding obstacle to a permutation proof.

## The remaining test

The [reduction](../../reductions/oeis-a373623.R2.H2.R1.lean) uses
the index bound to turn the R2 condition at a fixed doubled odd prime
power $m=2p^j$ into a finite test. Check through position $7(m-2)+1$
and include one more term for the right neighbor. When $m$ appears,
it must have an even predecessor or an odd successor. Injectivity
ensures the same value cannot occur later.

The finite rule takes the minimum eligible value up to
$(1+\sum l)\operatorname{target}(l)$ for history $l$. This endpoint
itself is unused and divisible by the target. Lean checks that the rule
agrees with the sequence defined using an infimum. The cutoff is a
correctness bound and can be expensive in direct evaluation.

The remaining hypothesis asks for arbitrarily large successful powers
for each odd prime. Both the reduction and its waiting-time proof passed
the stock checker, with the reduction staged for the latter.
