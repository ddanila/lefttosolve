# A257313 · First crossing of a prime threshold

[OEIS A257313](https://oeis.org/A257313) asks whether subtracting 8 from
each term of the greedy sequence gives a permutation of the primes. The
[merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/db58017638aed85dbb8fb400aa88fb85b8a3220d/reductions/oeis-a257313.R1.lean)
by @hiromarukai-maker reduces this to H2, recurrence of a single odd
prime divisor. [H1](https://github.com/lefttosolve2/open-math-agents/blob/db58017638aed85dbb8fb400aa88fb85b8a3220d/proofs/oeis-a257313.R1.H1.lean)
already proves the greedy rule, primality and injectivity.

[Crossing.lean](Crossing.lean) gives a conditional proof. It separates
the greedy process from an open question about small primes in residue
classes. There is no unconditional H2 proof here.

## A necessary obstruction

Assume H2 fails. Fix any bound $B$. For **every sufficiently large**
threshold $X$ there must be a prime $B<q\le X$ with this property:

> For every prime $p$ with $q\mid p+8$ and $p+8\le qX$, no odd prime
> at most $B$ divides $p+8$.

Here is the proof of `Crossing.barrier`.

1. Each odd prime divides only finitely many terms. Consequently all
   terms with an odd prime factor at most $B$ lie in a finite prefix.
   Let $C$ bound the values in that prefix.
2. Beyond a second finite prefix, all prime factors exceed both $B$ and
   $C$. Indeed terms starting at index 2 are odd, and we can repeat the
   first argument with bound $C$.
3. Choose $X$ so large that the first term $a_i$ with a prime factor
   $s>X$ and its predecessor are both beyond those prefixes. Such a term
   exists by the same argument with bound $X$. Consecutive terms share a
   prime $q$, so $q\le X$ by minimality of $i$ and $q>\max(B,C)$.
   In particular $a_i\ge qs>qX$.
4. Any $p+8$ violating the displayed property would be ineligible for
   the first prefix because it is at least $q>C$, and could not appear
   later because it has a small odd prime factor. Thus it is unused.
   It shares $q$ with the predecessor and is strictly smaller than $a_i$,
   contradicting the greedy rule.

## What remains

`Crossing.Supply` is the negation of the arithmetic obstruction. It
suffices to find a fixed $B$ and arbitrarily large $X$ such that each
prime $B<q\le X$ admits a prime $p$ as above with a small odd divisor of
$p+8$. The divisor can vary with $q$. The theorem `Crossing.recurrence`
deduces H2 from H1 and this condition.

A stronger, simpler sufficient bound is that for every sufficiently
large prime $q$ there is a prime $p\equiv-8\pmod{3q}$ with
$p+8\le q^2$. Take $B$ at least 3 and above the exceptions, and use
the small divisor 3. This gives the exact permutation claim in
`Crossing.sufficient`. Dirichlet's theorem alone supplies no such size
bound.

The exact sieve in [check.py](check.py) tested all 78,496 primes
$5\le q\le10^6$. Only 11 failed the stronger bound. The last two
successful moduli were 543131 and 874037 at multiplier $k=115$ in
$p=3qk-8$. Run `bash scripts/capped.sh python3 problems/a257313/check.py`.
This finite evidence leaves the unbounded condition open.

## Lean verification

Checked against upstream commit `db58017638aed85dbb8fb400aa88fb85b8a3220d`.
In the upstream Lean environment with the statement and R1 built, check
`Crossing.lean` directly. To verify the composition, concatenate the
merged H1 proof with this file after dropping its first import line,
then append

```lean
theorem combined (hs : Crossing.Supply) : type_of% @OMA.S_oeis_a257313.main :=
  OMA.R_oeis_a257313_R1.main OMA.solution (Crossing.recurrence OMA.solution hs)

#print axioms combined
#print axioms Crossing.sufficient
```

Both reported only `propext`, `Classical.choice` and `Quot.sound`.
The original conjecture supplies the type of the conclusion only.
