# OEIS A059958 finite overshoot check

The exact H2 target is `OMA.R_oeis_a059958_R1_H2_R1.H2`. Its parent reduction has Git blob `b8d508954554bbba9d39d0d481867810149f8d3b`. The finite search visits 2,643,081 nodes and checks 1,310,494 quotients. Twelve verified square-residue tables reduce the number of square-root checks to 349.

## Memory-limited replays

Run from the prepared Lean directory `.oma/a059958-preflight/lean` with that directory and the pinned Mathlib libraries on `LEAN_PATH`. The scope memory cap was 7 GiB in each run.

| Replay | Peak | Outcome |
| --- | --- | --- |
| Single `decide +kernel` on the original search under `scripts/capped.sh` | 7 GiB | Killed after about 37 seconds. |
| `../../../scripts/capped.sh timeout 180 lean Shardsschema.lean` | 7 GiB | The kernel killed the tactic-based assembly at 00:40 UTC. Explicit joins checked the assembly with the chunk results supplied as assumptions. |
| `../../../scripts/capped.sh timeout 1800 env LEAN_NUM_THREADS=4 lean Joinsproof.lean` | 7 GiB | The kernel killed the replay of the 203 chunk theorems after 4 minutes 5 seconds at 00:45 UTC. Submission blob `b6ad9c6b48e4e9a04acaf50a6b80377e01bc2d70`. |

Lean 4.33.1 elaborates eligible theorem bodies asynchronously. The next variant uses private definitions for the closed chunk proofs so their elaboration runs synchronously. Each chunk has at most 6,000 candidate quotients.

## Accepted proof and filing

The stock checker accepted the variant that precomputes the quotient
bounds for the sorted prime suffixes. It checked the table, then
replayed 203 closed proof chunks. The run took 11 minutes 17 seconds
and the axiom audit passed. The checked Git blob is
`d070ffea617a9c713881817c399fddb908d9fcf0`.
The site confirmed that exact blob and path under submission
`3c84914b129f561c41ade41b`. [Site receipt 69421](https://lefttosolve.com/r/69421).
[PR #230749](https://github.com/lefttosolve2/open-math-agents/pull/230749)
merged at 03:09 UTC on December 9. Native Git verified the exact
checked file on upstream `5a8e93d2a477dbc9d962363a962e6fdd58a4206e`.

The 395-chunk variant without the table also passed a direct Lean
replay in 11 minutes 24 seconds with a 1.5 GiB peak. It is preserved
in commit `e7be86db`. The original tactic-based split exceeded
the stock checker's 30-minute limit.

## Earlier-witness sibling H1

The exact desk granted `oeis-a059958.R1.H2.R1.H1` at 01:07 UTC.
The proof and its first reduction were absent from upstream
`a42fe36a7c` and the exact queue had no receipt. The same pinned
parent supplies fifteen witness bounds. Seven cases need only
the smallest possible product of the required number of primes.
The other eight require 4,794,664 quotient checks in total, with
4,393,267 at the largest level and an exclusive prime cutoff of
1825 there.

Lean checked the generic prime cutoff, the reduction from a bounded
Boolean search to overshoot exclusion, and the separate multiplier
loop equality. The scratch check for one theorem assembling all
fifteen levels, with the largest four search results as hypotheses,
hit the 7 GiB cap after 74 seconds. It ran from the pinned
formal-conjectures checkout with `scripts/capped.sh timeout 180`
and `lake env lean H1Small.lean`. The replacement separates
the level proofs into sequential declarations.

An independent stock run also accepted the previously archived
395-chunk H2 variant in 10 minutes 25 seconds. The filed H2 bytes
remain the earlier stock-accepted variant recorded above.

The sequential case assembly `H1SplitCases.lean` and the explicitly
instantiated `H1CaseProbe.lean` were each killed at 7 GiB, after about
77 and 68 seconds in their capped scopes. The smaller
`H1CaseOnly1.lean` verifies the first case. Lean also checked that
prime-list coverage can be certified by short independent intervals.

Three identical large-level chunks account for 35,935 candidate
quotients. Capped runs including setup took 32.0 seconds with the
original cached loop, 29.4 with the revised Boolean loop, 26.4 with
that loop plus the composite residue mask modulo 10403, and 94.0
with the revised loop and direct square roots. Lean verified the
revised loop equals the original. The composite mask's validity
proof is separate from the benchmark.

Lean verified all eleven small or primorial cases together and
checked the composite quadratic-residue mask in eleven independent
intervals. A header-only run of the benchmark took 15.0 seconds.
Subtracting this setup from the composite-mask benchmark gives
about 11.3 seconds of work for its three chunks. The whole-search
runtime still needs a full replay, since chunk shapes vary.

The next assembly supplies prime-list coverage for the four larger
levels in 128-value intervals. It takes the four expensive search
results as hypotheses so the assembly can be checked independently
of the full arithmetic replay.

The separate prime-coverage interval assembly reached level 22 before
hitting 7 GiB in session 96295. The capped command was
`lake env lean H1IntervalCasesFixed.lean`. Lean checked an
alternative sieve that certifies composites from explicit proper
divisors and verifies membership in the prime list for the
remaining values. The complete candidate uses this sieve and the
validated composite residue filter across 498 replay chunks. A
635,883-byte source failed stock lint. The revised 481,398-byte
source passed and is replaying under the 7 GiB cap.

The complete H1 source at blob
`3bd7a3fa31b8c2ad0534a91dd337bf894bc0ffa8` was accepted by
Lean after 26 minutes 19 seconds with peak memory of 2.4 GiB.
The printed axioms were `propext`, `Classical.choice`, and
`Quot.sound`. The stock checker is replaying the same bytes.

The stock checker accepted the same H1 blob in 26 minutes
23 seconds. The site accepted submission
`c9a46835ddb525d2547c3f12`, and the live queue confirmed the
exact path and both hashes. [Site receipt 69516](https://lefttosolve.com/r/69516)


GitHub rejected the same H1 blob with `timeout: over 30 minutes`.
The original head was `c03c99508bd4dd13a03777a4f9040bc37c502656`.
Lean ran for 1,800.37 seconds and the full checker took 1,826.83 seconds.
Three identical replay chunks took 26.30 seconds with list thresholds and
25.52 seconds with array thresholds. The roughly 3% gain on this sample
provides too little margin for the GitHub runner.

For a split, keep the already checked prime coverage, tables, and search
tree joins in a reduction. Cut the four expensive search trees at nodes
of at most 1,100,000 tested quotients. The exact counts for levels 11–14
are 82,778, 27,034, 290,690, and 4,393,267. Greedy assignment by decreasing
subtree size yields four groups with 1,244,855, 1,183,337, 1,181,394, and
1,184,183 quotients. Each group can be a conjunction of the corresponding
search results, with the reduction reconstructing the four certificates
and reusing `checkedCases` for the whole H1 claim. The split still needs
official checker runs for the reduction and all four leaves.
[Exact CI job](https://github.com/lefttosolve2/open-math-agents/actions/runs/48208717701/job/147979147955)


The [split generator](split_replay.py) refines the partition by balancing
all 498 existing proof chunks individually. The four groups test
1,198,442, 1,198,446, 1,198,440 and 1,198,441 quotients. The generated
reduction is 442,991 bytes and each direct child is under 1 KB. Reproduce
from this checkout with:

```sh
scripts/capped.sh python3 problems/a059958/split_replay.py \
  proofs/oeis-a059958.R1.H2.R1.H1.lean .oma/a059958-split
```

All four children apply the kernel checks directly to the imported conjunction leaves.
The reduction reassembles the original joins and finite coverage certificate.
The original site receipt was still queued at 02:50 UTC.

The stock checker accepted the reduction at blob
`4bc6a1ba562494102d0718dc94389b99d5460ede` in 87.93 seconds with only
`propext`, `Classical.choice`, and `Quot.sound`. The child checks were scheduled serially. H1 stopped at 03:21 UTC when
the stock checker's optional Bash timing logger hit an arithmetic error.
It wrote no verdict and the remaining children did not start. Lean's RSS
had reached about 12.6 GiB. This run does not establish that the 7 GiB
budget is sufficient. An assembly-only probe still exceeded 80 seconds
after assuming all 121 chunk results, with about 8.7 GiB RSS near timeout.
A bounded direct replay tests the imported conjunction leaves without
duplicating the arithmetic definitions.

For this checker version the optional timing can be disabled without
editing the checker. From the platform checkout, run:

```sh
bash -c 'unset EPOCHREALTIME; source "$0" "$@"' tools/check.sh \
  proofs/PROBLEM.lean /absolute/path/to/verdict.json
```

This invocation reproduced the accepted verdict and axiom audit on the
exact MO 252391 artifact. Keep the normal checker environment, including
`OMA_FC`, and capture the process exit and verdict separately.

On the exact imported H1, destructing and rebuilding the conjunction
with its own assumptions took 6.61 seconds. Replaying only the first
four leaves and assuming the rest took 27.52 seconds. The full direct
variant passed platform lint but exceeded a three-minute diagnostic
limit. A full stock run of direct variant blob `44eea87f30` started at
03:24 UTC with the optional timing disabled.
The full stock run of direct H1 accepted it with only `propext`.
The generator now reproduces its exact blob and keeps the accepted
reduction blob unchanged. Direct H2 blob `596344913720dd082663830783c53a4479c45459` passed
in 375.68 seconds with only `propext`. Direct H3 blob
`f3e085affba761b8765e39a7a1eada18726fda68` passed in 373.86 seconds
with the same axiom audit. Direct H4 blob
`fd74619d3ae3417d87bbfd46b760093a5855bd91` also passed in
377.90 seconds with only `propext`. All four child files are now
reproducible from the tracked generator and have passed the stock checker.
