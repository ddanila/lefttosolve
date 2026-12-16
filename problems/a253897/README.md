# Two greedy permutations

The Lean statements for [A253897](https://oeis.org/A253897) and
[A252984](https://oeis.org/A252984) include the initial 3 or 4 in both the
running sum S and product P. This follows the data and the PARI code for
A252984. Both use zero-based indexing.

For S positive and P at least 3, the candidate (P − 1)S exceeds S and is
therefore unused. The new sum PS divides the new product. Taking the least
candidate is always legitimate, so every term is positive and fresh.
The [reduction](../../reductions/oeis-a253897.R1.lean) proves this and
injectivity without any assumption about growth.

The rule sees only membership, sum and product. Reordering the prefix
preserves the next term and all subsequent choices. The [finite
certificate](../../proofs/oeis-a253897.R1.H1.lean) checks every proposed
choice after 3 against all smaller natural numbers, then checks that the
50 entries are a permutation of 1 through 50.

## Remaining infinite question

Let S(k) be the sum after k terms and T(k) = k(k+1)/2. If a positive b is
missing, adjoining b gives k+1 distinct positive terms. Thus
T(k+1) − S(k) ≤ b. Unboundedness above of this difference along the
common orbit would prove coverage. Infinitely many exact restarts would
suffice, as would S(k) − T(k) ≤ k/2 along any unbounded subsequence.
Neither follows from injectivity alone. H2 is sufficient and has not
been proved necessary.

## Transferring a solution between the entries

[Common.lean](Common.lean) checks a second list of 49 choices starting
at 4. Both prefixes have the same elements at length 50. The orders
differ, including at index 49, where the entries are 45 and 50.
The theorem `CommonRestart.tail` proves equality at every index 50+n.
The theorem `CommonRestart.equivalent` proves the equivalence of the
two full Lean targets, including their different formulations of
surjectivity. Both axiom reports contain only `propext`, `Classical.choice`
and `Quot.sound`. The comparison is local research.

Run `bash problems/a253897/check.sh` from the project root using the
cached Lean and Mathlib installation and the upstream statements in
`.oma/upstream-lint`. The two statement modules contain the original
open declarations. Their proofs are never used.

## The first skip after a restart

Suppose the first k terms are exactly 1 through k in some order. Write
S = k(k+1)/2. For k ≥ 3 the next term equals k+1 precisely when k+2
is composite. Indeed the divisibility test for k+1 simplifies to
k+2 dividing twice k!. A prime k+2 cannot divide this product. A composite
k+2 divides k! using two distinct factors, or for a square a² using
a and 2a.

[Barrier.lean](Barrier.lean) also gives an upper bound on the next term
for k ≥ 23, even when k+2 is prime. Put N = k+2 and r = ⌊√N⌋. Choose
t from r and r−1 with the parity of N. The integers (N+t)/2 and N−t
are distinct and lie between 1 and k, so their product divides k!.
Subtracting S from that product gives a fresh admissible candidate
k+1+(N−t²)/2 ≤ k+1+2r. The greedy choice can only be smaller or equal.
The Lean theorems verify the arithmetic test and candidate bound.
Run the file with Mathlib and autoImplicit disabled.

Running `scripts/capped.sh python3 problems/a253897/restarts.py` from the
repository root found a record gap of 154 between returns at lengths 2709
and 2863. The last return through 12000 was at 11985, giving H2 for every
b ≤ 11985 by taking n = 11935. The jump bound assumes an exact prefix,
so it gives no control over the time until the next return.
