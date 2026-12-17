# Prime factors on paths above 7

[OEIS A327977](https://oeis.org/A327977) asks whether the inverse tree
of the arithmetic derivative D rooted at 7 has an infinite path.
[PrimeGrowth.lean](PrimeGrowth.lean) proves that such a path exists if
and only if, for every bound B, there is a number n with some iterate
of D equal to 7 and a prime p > B dividing n exactly once.

For any prime p, divisibility by p^p persists under D. In the summand
for p, dividing by p loses one factor. If the exponent was exactly p,
the coefficient restores it. A larger exponent already leaves enough
copies. The other summands retain every copy. Since p^p cannot divide
7, each node has exponent below p. Thus using only primes up to B would
bound every node by the product of (p+1)^p over integers p from 0 to B.
An injective infinite path exceeds that bound. Moving back toward the
root, a prime with exponent at least two must still divide the parent,
so its first occurrence has exponent one.

Conversely, the [fiber bound](../../proofs/oeis-a327977.R1.H2.lean)
bounds the first k levels by iterated squaring starting at 7. A larger
prime forces a deeper node. Iterating D gives a node at depth k, which
supplies H1 of [@para1lel’s proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/255439).
The finite branching argument there credits @perturbedmuffin.

The missing step is to produce these primes for arbitrary B. Neither
a single long branch nor a search confined to finitely many primes
can establish the criterion.

## Local verification

Compile the following modules in order on the same Lean search path.
Use the upstream statement as `OMAStatements.S_oeis_a327977` (Git blob
`5c30a27a267c9a3ac7fb4e3818b2cae8c3a39616`), the proposed reduction as
`OMAReductions.R_oeis_a327977_R1` (blob
`9286dcaff7779e6496007595bc8c5aec8c6f1d0a`), and the checked H2 proof as
`Fiber`. Then run Lean on PrimeGrowth.lean. The audit of
`PrimeGrowth.criterion` reported only `propext`, `Classical.choice` and
`Quot.sound`. The proof uses the proposed reduction, without assuming
the conjecture in the statement module.
