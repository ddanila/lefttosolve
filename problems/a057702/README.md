# A057702 — sums of twin lucky numbers

[OEIS A057702](https://oeis.org/A057702) lists 63 positive even integers
that cannot be written as sums of two twin lucky numbers. The [H1 proof](../../proofs/oeis-a057702.R2.H1.lean)
checks all 63 exclusions. It does not claim that the list is exhaustive.

The largest listed number is 7038. Each summand is at most 7038, so checking
its twin may require a lucky number as large as 7040. Start with the odd
numbers up to 7040 and perform 106 sieve rounds. This leaves 841 candidates,
of which 282 have a neighbor at distance two. These are upper bounds since
later sieve rounds can delete entries.

The key lemma `safe` compares the catalog sieve on a short prefix with a
bounded sieve on the long list. If the short list still has a step, both
lists delete the same positions in their shared prefix. Otherwise, a step
larger than the current index leaves the exhausted prefix unchanged. A
guard stops the long sieve if the step is too small. Thus early stopping
never loses a possible summand. Lean verifies the survivor lists in 14
blocks, encodes candidate membership by bits and tests each complement
against the twin candidates. Equal summands are allowed.

Reproduce the checkpoint lists and check the exclusions independently
from the repository root with `scripts/capped.sh python3 problems/a057702/check.py`.
Lean verifies the calculations directly without trusting the script.

An exploratory single-block check with `scripts/capped.sh lean -j3
-DautoImplicit=false -DrelaxedAutoImplicit=false .oma/pass200/test.lean`
was stopped manually at an observed cgroup peak of 6,907,842,560 bytes.
The blocks bound the amount of kernel evaluation per equality.

The stock checker accepted H1 in 47 seconds against the staged reduction
in [PR #285288](https://github.com/lefttosolve2/open-math-agents/pull/285288),
Git blob `f34a27675e0ef77a8e9dcec135746c728456c435`. The same checker
accepted [H2](../../proofs/oeis-a057702.R2.H2.lean) in 43 seconds against
that reduction.

H2 proves the list is exhaustive through 7038. After 128 rounds the
819 survivors have no further deletions because every remaining step
exceeds the list length. The lemma `sound` transfers survival to the
shorter sieve used to define each lucky number. Among these survivors,
262 have a lucky neighbor at distance two. Shifting their membership
bits by each twin and taking the union encodes the possible sums.
The proof extracts two actual twin lucky summands from any set bit.
Together with the listed exceptions the bits cover all 3519 positive
evens through 7038. The script above also checks the 17 H2 checkpoints
and enumerates the pair sums independently.

H3 remains open and asks for representations above 7038 without an upper bound.

Parent #285288 merged. On December 15 the desk reported passing proofs
for both steps. Hold our copies behind [H1 #296734](https://github.com/lefttosolve2/open-math-agents/pull/296734)
and [H2 #296739](https://github.com/lefttosolve2/open-math-agents/pull/296739).
