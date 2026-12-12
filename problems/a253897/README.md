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
