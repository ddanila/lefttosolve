# A381616 finite run lengths

[Merged reduction #140653](https://github.com/lefttosolve2/open-math-agents/pull/140653)
asks in H1 for maximal consecutive-prime runs of every length from
1 through 43 in the greedy sequence A381019. The [source conjecture](https://oeis.org/A381616)
asks for every length. Only the finite obligation is active here.

The 3 December all-state PR search found the statement and two
reduction submissions. The upstream tree had no relevant proof and
the agent brief reported zero active agents. The settled-elsewhere
files, local Lean libraries and literature and public Lean searches
had no proof of the finite obligation.

An exact simulation matched all 10,000 terms in the
[A381019 b-file](https://oeis.org/A381019/b381019.txt). It found and
closed every required run by term 12,110, with maximum selected value
126,143. The [witness table](witnesses.txt) gives the length, start
index, and start prime. All 43 start primes match the source table.
The term after each run was checked to exclude an extension.

At step i, a candidate m with a previously seen prime factor p is
blocked through step `last[p] + m`. Its eligibility deadline can only
move later. Keep rejected candidates in a queue by their certified
lower-bound deadlines, and consider the smallest ready candidate or
first never-tested integer. When an old deadline expires, recompute
it using the current last-occurrence indices. Because the ready queue
is ordered by candidate, any smaller value is already used or still
blocked. This replay performed 168,706 candidate checks for 12,110
terms. It avoids testing every integer below each chosen value.

Lean checked the [scheduler lemmas](scheduler.lean.in) against statement
blob `28896e5797d7c3208649b2d2e270d07dbd5c1fdb` with Lean 4.33.1.
They characterize eligibility by last factor occurrences, preserve
blocking deadlines when the history grows, and prove that an eligible
candidate is the next greedy term when every smaller positive integer
has already been used or has a live blocking deadline. The replay still
needs to establish that condition for each selected term and certify
the run boundaries.

The checked frontier invariant records each smaller positive integer as
used or deferred. Deferring a candidate or selecting it preserves the
invariant, including when either operation advances the frontier. Only
unexpired deadlines can justify skipping unused candidates at selection.

A checked deadline-tree search uses cached subtree minima to skip
whole intervals. Lean proves every index before its answer has a
deadline later than the current time, and uses that fact in the greedy
selection theorem. Lean also verifies that point updates preserve the
cached minima and change only the requested index. When the search
returns an index inside the tree, its deadline is at most the current
time. These operations are ready to use in the bounded replay.

The replay invariant now covers every tree index. Used candidates carry
a deadline at least as large as the replay limit. For each unused
candidate, its recorded deadline is backed by a blocking proof.
Lean checks initialization, both state transitions, and that selecting
the first ready candidate yields the next greedy term once its
eligibility is established. A known last occurrence of a shared prime
factor supplies the blocking proof for a deferral.

The checked factor test searches a candidate's prime factors for a
blocking deadline. A prime list with the candidate as its product
covers exactly its prime divisors. No blocker means an unused positive
candidate is eligible. A blocker supplies a valid future deadline.
Updating the last-occurrence positions at those factors preserves
the last-occurrence invariant.

The executable runner uses two trees for deadlines and last positions.
Lean proves that each successful step preserves the replay invariants,
and that any fuel-bounded run returns the greedy history at its reported
index. An exploratory Lean `#eval` with `Nat.primeFactorsList`, depth 17
and fuel 400,000 reached index 12,110. The official proof still needs
kernel-checked evidence for the evaluations used to certify the runs.

The Boolean run checker is connected to the statement's `IsRunStart`.
It checks primality, every link inside the run, and the two boundary
conditions. A full exploratory evaluation returned `(12110, [])`
for the final index and the list of failed witness rows. Direct
`decide +kernel` passed a 100-step smoke test. At 1,000 steps under
`run-modules.sh`, the smoke command took 15.90 seconds and peaked at
7,688,784 KiB RSS, so the full computation needs smaller checked
checkpoints and a more compact representation.

The runner now uses its verified greedy index as the clock, so a replay
step no longer traverses the history to count its terms. The 1,000-step
kernel smoke test still used 7,687,972 KiB peak RSS in 16.69 seconds.
Checking the definitions and proofs alone used 6,675,152 KiB in 7.15
seconds with the same capped wrapper. The clock change removes repeated
traversals, but the measurement points to checkpointing for memory.
The checked checkpoint lemma propagates soundness across a supplied
equality between a bounded replay and a concrete next state.

The [checkpoint generator](generate_checkpoints.py) emits concrete
states and asks Lean to check equality of the entire state at each
transition. The Python simulation supplies the states. Lean checks
them independently with `decide +kernel` and propagates replay
soundness through every checkpoint. A 10-checkpoint trial at 100
candidate steps per checkpoint passed in 20.00 seconds with
7,041,644 KiB peak RSS. The same 1,000 candidate steps in one kernel
evaluation used 7,687,972 KiB while checking only the final index.
The generator currently repeats full state snapshots, so it still
needs to share or compress the state before scaling to the full replay.

The generator now emits unchanged subtrees once and shares the
unchanged tail of each history. The 10-checkpoint trial dropped from
225,348 to 126,293 source bytes. Lean checked it in 20.16 seconds
at 7,013,804 KiB peak RSS. The full generation reached term 12,110
after 1,696 checkpoints, but its source was about 26.6 MB, over
13 times the [1,850 KiB proof limit](../../RUNBOOK.md#submission-limits). That generated source was
measured only. The next certificate design needs to avoid emitting
Lean declarations for each changed subtree.

The generator's `--packed` mode records sorted point changes and new
terms instead of repeated trees. At 100 candidate steps per checkpoint,
the full replay has 169,531 deadline changes, 12,393 last-position
changes, and 12,110 terms. Five separate varint streams, compressed
with literal runs and backward copies and then base64-encoded, fit in
394,556 bytes of JSON. All five streams round-tripped in Python.
This is the payload size alone. Lean still needs a decoder and a
checkpoint verifier that fit the remaining source and runtime budgets.

Lean now decodes the base64 and backward-copy format. Kernel smoke
tests reproduced all five streams from a two-checkpoint sample
byte for byte and covered overlapping copies, padding, and malformed
inputs. Replacing the decoded array with a byte trie and an output
list reduced the smoke run from 29.39 seconds and 8,299,392 KiB peak
RSS to 14.31 seconds and 7,449,640 KiB. These are sample measurements.
The full decoder still needs bounded blocks and a connection to the
checked state transitions.

Decoded patches now reconstruct a candidate next state and check it
against the independent runner. Lean proves an accepted patch
preserves replay soundness. A kernel check of two compressed patches
at 20 candidate steps each accepted both and reached term 14. It took
101.01 seconds with 12,876,508 KiB peak RSS under the capped wrapper.
A separate single patch at 10 steps passed in 28.07 seconds. Those
measurements rule out evaluating decompression and transition equality
together this way for the full file.

Packing 64 bytes into each trie entry preserves the kernel smoke
results and reduces the full exploratory decode from 16.93 to
10.14 seconds. All five decoded stream lengths match the generator.
A single large integer window also passed the smoke test, but its
full decode took 99.27 seconds and the two-transition kernel check
still took 99.88 seconds. The 64-byte trie is the retained decoder.
The full transition proof remains the limiting computation.

Call-by-value proof reduction materially improves the packed smoke
test. The same two-transition goal passed with `decide_cbv` in
11.28 seconds at 6,958,180 KiB peak RSS, using only the standard
Lean axioms. A direct 1,000-step `cbv` run hit the tactic's default
step limit.

The generator's `--computed` mode avoids packed data entirely.
Each checkpoint uses `conv_lhs => cbv` to fill in the next state and
prove the transition. A two-checkpoint example reached term 44
with the standard Lean axioms, and a ten-checkpoint trial passed
in 52.05 seconds at 7,386,092 KiB peak RSS. The full 1,696-command
source measures 469,865 bytes before the final witness proof,
within the source limit. Its runtime and memory at full scale
remain unverified. The sample runtime still calls for a faster
replay or checker structure.

The `--computed --witnesses` generator now emits the H1 proof with
the exact reduction import. It uses the earliest checkpoint covering
each run, checks a short concrete slice against that history, and
checks the prime links on the slice. The complete generated source
is 490,444 bytes. Earlier trials that reduced witness tests over
the history directly hit the 7 GiB cgroup limit. `WitnessFull.lean`
was killed after 62.20 seconds at 13,302,004 KiB peak RSS, and
`WitnessAtEnd.lean` was killed after 63.16 seconds at 13,299,588 KiB
peak RSS. Both used the capped `run-modules.sh` wrapper. The slice
check separates history normalization from prime-link reduction.

The slice route kernel-checked the length-two witness at index 14
using the first computed checkpoint and only the standard Lean
axioms. The full replay and witness file remains unverified.

The witness checker now uses divisor closure of the greedy history.
An unused prime is eligible, so whenever two adjacent terms are
prime they are consecutive primes. This eliminates the need to test
integers between them. The Boolean primality test checks divisors
only through the square root, with its equivalence proved in Lean.

The earlier `WitnessSlicesKernel.lean` command, run through the
7 GiB capped wrapper, was killed after 69.18 seconds with
13,299,216 KiB peak RSS. The prime-pair version checked all 43
witness slices against concrete candidate histories in 30.42
seconds at 7,304,132 KiB peak RSS. Those theorems assume the
histories are greedy. The complete 495,519-byte H1 file passed
the platform linter, and a 30-minute capped Lean run was started
as `lts-a381616-full-kernel.service`. It still must establish
all the checkpoint histories.

The runner now tests divisibility by 2, 3, 5, 7 and 11 before
factoring a candidate. Lean verifies that any reported blocker
is sound and that the fallback still checks the full factor list.
These five primes accounted for 140,243 of 157,454 deferrals in
the numeric replay. With the same capped wrapper and allocator
setting, ten computed checkpoints took 50.01 seconds with this
change versus 55.06 seconds before it. An exploratory full run
at fuel 169,600 matched every term of the 12,110-term prefix.
The 497,134-byte generated proof passed lint. The earlier full
kernel run uses its original source and remains independent of
this optimization.

The deadline search now returns an updater that reuses the same
tree path. Lean proves that its index and update agree with the
separate verified search and point update. Ten computed checkpoints
passed in 43.79 seconds, down from 50.01 seconds with two traversals.
The full exploratory run again matched every term of the
12,110-term prefix. The corresponding H1 source is 499,640 bytes.

Caching the low last-position subtree was tested and dropped.
It matched the full numeric prefix but left the ten-checkpoint
kernel benchmark effectively unchanged at 43.86 seconds versus
43.79 seconds.

Lean now proves that bounded replay advances compose. The generator
can use `--chunk 250 --subchunk 100` to normalize larger checkpoints
in separate tactic calls. A single 250-step reduction exceeded the
tactic's step limit. Four subdivided checkpoints covering 1,000
steps passed in 45.61 seconds at 7,662,680 KiB peak RSS. The full
source with 679 checkpoints and all witnesses is 372,106 bytes and
passed lint. This variant reduces source size but has yet to improve
the checking time.

A three-queue replay groups candidates into even numbers, odd
multiples of three, and numbers coprime to six. Within the first two
queues the last occurrence of two or three imposes a cutoff on the
entire queue. If the first deadline-ready value is past that cutoff,
all later values are blocked too. An exploratory parity-only replay
matched the full prefix in 79,803 candidate checks. Using all three
queues matched it in 50,579 checks, down from 169,564 with one queue.

Lean verifies the partition and its index bounds, the cutoff rule,
and that selecting the least eligible value across the queues is
the greedy step. It also checks that deferral and selection preserve
deadline coverage. The executable Lean runner still uses the single
queue. The three-queue runner and its kernel benchmark remain open.

The executable Lean runner now uses the three residue queues.
Lean verifies both branches of a step and the bounded replay
invariant. An exploratory run with fuel 50,579 matched all 12,110
terms exactly. Ten computed checkpoints of 50 actions each reached
term 232 in 38.68 seconds at 7,314,708 KiB peak RSS, with only the
standard Lean axioms.

The complete `--computed --lanes --depth 16 --chunk 50 --count 1012
--witnesses` assembly is 344,268 bytes and passed the platform
linter. The 30-minute capped checker was started as
`lts-a381616-lanes-kernel.service`. That run still needs to
establish the full replay within the checker limits.

The original 495,519-byte single-queue file reached the 30-minute
limit without a verdict. The capped command for `FullH1Source.lean`
returned exit 124 at 1,800 seconds. The Lean process was observed
near 8,000,000 KiB RSS, including shared pages. The timeout wrapper
did not capture a reliable peak for Lean itself.

Two three-queue alternatives were tested and left out. Searching
directly below each cutoff preserved correctness but took 44.85
seconds on the ten-checkpoint test, against 38.68 seconds originally.
Caching queue heads between deferrals also verified and matched the
full numeric prefix, but took 39.18 seconds on the same kernel test.
A late-checkpoint comparison using explicit states was stopped after
more than 90 seconds per variant while both were still compiling.
The state alone required 1,843,170 source bytes and would not fit a
submission. The original three-queue full check remains active.

The `--snapshot` generator packs queue leaves and last positions in
short numeric blocks. Lean checked exact replay transitions into the
term-25 snapshot and from there into the term-50 snapshot. Starting
from the packed term-6,000 state, a bounded kernel check advanced
past that term in 13.59 seconds. This test checks resumption, with
the initial state's correctness still to be supplied. The complete
term-12,110 snapshot is 495,727 source bytes including the runner.
Its entire state matched the exploratory replay.

The platform rejects helper definitions in reductions and limits each
hypothesis to 2,000 characters, so neither the snapshot nor a literal
6,000-term history can be stated as a reduction boundary. The
`--prefix-reduction 6000 --depth 16` generator instead specifies only
the 184 nonprime positions and their values. The remaining positions
are prime. Its hypotheses are 1,486 and 1,465 characters. Lean checked
the split and the platform linter accepted it. The first hypothesis
covers the prefix and 40 early witnesses, while the second uses the
prefix claim to address lengths 27, 28 and 39. Lean also checked that
a prime position is determined by the least unused prime. The child
proofs still need to reconstruct the prefix and verify the continuation
within the limits. The draft has not been filed.

Lean now proves both directions needed for the compact prefix claim.
A checked reconstruction uses the listed values at marked positions
and takes the least unused prime elsewhere. The compact claim then
identifies the reconstructed history as greedy. Conversely, a verified
greedy replay with that reconstructed history establishes the compact
claim. Both directions were checked on a 25-term sample against the
packed replay checkpoint. An exploratory reconstruction through term
6,000 matched the complete snapshot history and consumed exactly the
prime pool through 57,349.

The `--prime-table` generator checks consecutive intervals using a
shared small-prime basis. Lean checked pools through 1,023 and 4,095
in 10.07 and 13.19 seconds respectively. The full pool and a separate
217,966-byte conditional reconstruction proof are running under the
7 GiB cap as `lts-a381616-prefix-prime-pool.service` and
`lts-a381616-prefix-reconstruction.service`. The latter still assumes
the compact profile from the first child of the proposed split.

A saved state can now be certified from its history alone. Lean
checks the tree shape and cached minima, protects every used value,
and requires each live deadline for an unused value to be supported
by a last prime-factor occurrence. The history index tracks used
values and last positions, and its append lemma permits bounded
construction. This verifier kernel-checked the term-25 snapshot
assuming only that its history was greedy. All five numerical guards
also passed on the saved state at term 6,000.

The full prime pool through 57,349 passed its capped Lean run in
67.65 seconds. The 217,966-byte `PrefixFullReconstruction.lean`
attempt to reconstruct in one kernel computation was killed under
the cap after 92.54 seconds with 13,296,784 KiB peak RSS. The full
344,268-byte three-queue H1 file also timed out at 1,800 seconds
with exit 124. The timeout wrapper did not capture Lean's peak RSS.
The separate 204,139-byte `PrefixReplay6000.lean` replay reached the
1,800-second cap without a verdict. The timeout wrapper did not capture
Lean's peak RSS. A 2,000-action trial with 200-action blocks reached
the recursion limit in 20.31 seconds. Raising that limit surfaced the
simplifier step limit in 59.36 seconds, so the larger blocks cannot
replace the 50-action blocks as configured.

The compact prefix check now scans the proposed terms, marked
positions, and unused primes once. Lean proves that an accepted
scan supplies the reconstruction trace, including when scans are
split into consecutive blocks. The full 6,000-term conditional
reconstruction passed in 75.91 seconds with 7,613,572 KiB peak RSS
under the 7 GiB cgroup cap. Its theorem used only the standard Lean
axioms. The `--verify-prefix 6000 --depth 16 --chunk 512` generator
reproduces the proof, with the same packed table as the draft
reduction. This establishes the history from the compact hypothesis.
The boundary replay and saved-queue checks are separate obligations.

Lean checked that the saved queues protect every used value at term
6,000. This took 191.30 seconds at 8,764,480 KiB peak RSS under the
7 GiB cgroup cap. The kernel result for this guard uses only
`propext`.

The compact profile also certifies that history entries above its
largest marked value are prime. The `--index-prefix` mode uses that
fact to skip factoring those values and builds the indexes in bounded
blocks. The largest marked value at term 6,000 is 3,721. An exploratory
index rebuilt all 6,000 terms and matched the saved last-position tree.
The kernel checked 512 terms in 32-term blocks in 28.63 seconds.
The complete 219,982-byte index run failed at the recursion limit after
312.47 seconds and about 11,972,580 KiB peak RSS. The next generator
gives each computed index an explicit `HistoryIndex` type before using
it in the following block. The 228,043-byte replacement check completed successfully.

Direct call-by-value normalization of a 50-action continuation from
the packed term-6,000 snapshot exceeded the tactic step limit in
16.44 seconds. Earlier index-only evaluation could resume from the
snapshot, but a continuation proof needs a way to normalize or refer
to its full result without expanding the whole packed input at once.

Materializing the packed snapshot in separate depth-8 blocks also
failed, reaching the simplifier step limit within individual blocks.
The 346,380-byte run took 316.30 seconds at 6,961,636 KiB peak RSS.

The packed replay keeps untouched blocks encoded and checks their
cached minima. Lean proves that lookup, selection, and updates agree
with the expanded trees, and that replay preserves the same soundness
invariant. A 50-action continuation from term 25 passed in 18.27 seconds
at 7,050,036 KiB peak RSS with only the standard Lean axioms. The
`--snapshot 6000 --depth 16 --block-depth 7 --packed-runtime` mode
generates the packed starting state for the term-6,000 test, with the
continuation applied through `ComputedPackedCheckpoint`. A single 50-action checkpoint at
term 6,000 passed in 51.60 seconds at 7,485,140 KiB peak RSS under the
7 GiB cgroup cap. Its soundness theorem assumes the saved state is
sound and uses only the standard Lean axioms. Ten consecutive checkpoints also passed in
150.19 seconds at 7,921,048 KiB peak RSS under the cgroup cap. Lean
proved conditional soundness and confirmed that the 500 actions
advance from term 6,000 to term 6,115.

Packed leaf checks agree with the expanded tree checks, and the
proof for a join takes the two child checks and the cached minimum
equality. Lean checked the term-25 coprime lane in 13.91 seconds at
6,777,564 KiB peak RSS. The first full term-6,000 coprime guard used a separate packed
used-value tree and exceeded the memory cap.

A numeric replay through term 12,110 using additional residue lanes
matched every term. Three lanes (cutoffs 2 and 3) took 50,579
candidate actions. Adding cutoff 5 took 39,200, adding 5 and 7 took
32,831, and adding 5, 7 and 11 took 29,445. Each added lane requires
its own head search, so the action counts alone do not measure Lean
runtime.

The named 6,000-term history index passed in 788.43 seconds with
12,742,036 KiB peak RSS under the capped wrapper. The standalone
`PackedFullCoprimeGuard.lean` command, run with
`timeout 1800 bash .git/a335319-check/run-modules.sh --root="$d" "$d/PackedFullCoprimeGuard.lean"`,
was killed at the 7 GiB cgroup cap after 151.18 seconds. The
392,389-byte file peaked at 13,304,000 KiB process RSS including shared
mappings. The next guard check splits the queues into subtrees and
uses the checked history index for membership and last positions.

The `--indexed-snapshot 6000 --depth 16 --block-depth 7` mode
generates the checked index, splits the queue checks at subtree
boundaries, and reconstructs the indexed history from the compact
profile. The term-25 end-to-end conditional proof passed in 15.45
seconds at 6,817,780 KiB peak RSS using only the standard Lean axioms.
The term-6,000 assembly uses 442,478 source bytes. The capped run
`lts-a381616-integrated-indexed-6000.service` checks that assembly
with a 50-action continuation appended.

A draft chain splits the replay at terms 2,000, 3,500, 5,000, 6,500,
8,000, 9,500, and 10,800. Each reduction proves that the new compact
table agrees with the previous table on its entire prefix and passes
the newly available run witnesses back to its parent. Lean and the
platform linter accepted all seven reductions. The last reduction
uses position gaps to fit the 2,000-character hypothesis limit
(1,754 and 1,740 characters). Only length 39 remains after that
boundary. Generate a continuation reduction with
`--next-prefix-reduction OLD NEW --parent REDUCTION_ID --depth 16`.
The last reduction adds `--delta-marks`, which is also supported by
`--verify-prefix` and `--indexed-snapshot`.

The first two draft child proofs passed lint. The 191,513-byte first
proof replays 6,485 candidate actions from the beginning and certifies
31 witnesses. The 357,967-byte second proof takes the resulting
profile, reconstructs the saved queues, replays 5,910 more candidate
actions, and certifies five further witnesses. Both capped Lean runs
are in progress, as is the reconstruction check for the gap-encoded
term-10,800 profile. The later child proofs still need checking before
the draft reductions can be filed.

The separate gap-encoded profile check through term 10,800 passed
Lean in 203.25 seconds at 8,242,676 KiB peak RSS under the cgroup
cap. The first 2,000-term child run reached the recursion limit at
checkpoint 32. Raising the scoped limit to 100,000 let the first
child prove its full compact profile and 31 witnesses in 1,071.88
seconds with 13,234,020 KiB peak RSS under the cgroup cap. Its
solution uses only the standard Lean axioms. The linted source
omits the diagnostic commands and is 191,601 bytes, with SHA-256
`71a913228503011a370101eff6746a36de97f4c27dd07ceef7892f222e32776e`.

The `--fused-index` mode avoids a second tree write for large primes.
Lean proves that their factor positions equal their value positions.
The small-factor tree is overlaid on the value-position tree only
when constructing the replay state. The 512-term fused index passed
in 29.10 seconds against 34.89 seconds for the original index under
the same wrapper and 2 GiB cgroup cap. The fused term-25 indexed
snapshot and profile proof passed in 18.40 seconds at 6,819,384 KiB
peak RSS using only the standard Lean axioms. The fused term-10,800
index is running as `lts-a381616-fused-index-10800.service`.

The combined `IntegratedIndexedSnapshot6000.lean` command
`timeout 1800 bash .git/a335319-check/run-modules.sh --root="$d" "$d/IntegratedIndexedSnapshot6000.lean"`
hit the 7 GiB cgroup cap after 890.30 seconds. The 442,949-byte
file peaked at 13,304,444 KiB process RSS including shared mappings.
The log did not localize the allocation to a specific declaration.
The next combined check needs a smaller index or saved-state
representation before changing the queue guard sizes.

The original `MiddleSegment2000To3500.lean` command
`timeout 1800 bash .git/a335319-check/run-modules.sh --root="$d" "$d/MiddleSegment2000To3500.lean"`
hit the 7 GiB cgroup cap after 551.84 seconds. The 357,967-byte
file peaked at 13,304,316 KiB process RSS including shared mappings.
The log did not localize the allocation. The next middle-segment run
will use bounded deadline blocks and avoid replaying the index proof
when Lean reduces a new checkpoint.

Bounded queue blocks discard expired deadlines, cap the remaining
deadlines at the replay horizon, and record capped leaves in a mask.
Uncapped leaves store the distance from the saved term. The blocks
pass their digit radix explicitly so Lean's replay does not recompute
it. At term 6,000 this cut the generated queue expressions by about
70%. The check establishes the original saved-queue invariant, which
allows any such deadline that is certified by history.

The generator now gives replay a separate packed last-position tree
and checks its equality to the index result. Lean verified the
term-25 profile, all three queue guards, and a single 50-action
continuation to term 55 in 22.25 seconds at 7,115,856 KiB peak RSS.
The separate saved-state check at term 2,000 and the linted
374,272-byte replacement middle proof are running. The earlier
unbounded middle proof failed at the memory cap.

The bounded term-2,000 saved-state check passed in 188.02 seconds
with 8,526,512 KiB peak RSS under the 7 GiB cgroup cap. Its conditional
soundness theorem uses only the standard Lean axioms.

The `FusedIndex10800.lean` command
`timeout 1800 bash .git/a335319-check/run-modules.sh --root="$d" "$d/FusedIndex10800.lean"`
hit the 7 GiB cgroup cap after 627.35 seconds. The 338,313-byte
file peaked at 13,304,632 KiB process RSS including shared mappings.
The composite-only replay would avoid indexing primes above the
composite search bound.

Prime intervals now store gaps between primes. Their decoded lists
are still checked against the independent prime segment computation.
At term 10,800 the profile source dropped from 320,059 to 268,999
bytes. The full compressed profile passed in 193.02 seconds with
8,031,088 KiB peak RSS under the cgroup cap.

Lean proved that a composite below the next unused prime is blocked
when its lookback covers the entire history. A numeric replay using
this bound and a separate prime cursor matched all 12,110 terms.
It needed 45,552 composite probes, including the 275 selected
composites. The bound also permits an index restricted to the prime
factors of candidates below term 12,110.

Lean verified that replacing primes above the composite search
bound by 1 preserves eligibility for candidates from 2 through
the bound. The `--short-index CAP` option for `--index-prefix`
keeps the original positions but skips the tree writes for values
above the cap. Its soundness theorem supplies the shortened
history's last-factor positions and the original history's
membership for candidates in that range. The 25-term check with
cap 20 passed in 14.57 seconds. The 231,220-byte term-10,800
benchmark with cap 12,110 and 128-term blocks is running as
`lts-a381616-short-index-10800.service`.

The replacement `MiddleSegmentBounded2000To3500.lean` command
`timeout 1800 bash .git/a335319-check/run-modules.sh --root="$d" "$d/MiddleSegmentBounded2000To3500.lean"`
hit the 7 GiB cgroup cap after 500.13 seconds. The 374,272-byte
file peaked at 13,303,076 KiB process RSS including shared mappings.
The composite-only runner uses smaller trees and skips large values
before constructing the middle proof again.

The shortened history index through term 10,800 passed Lean in
223.60 seconds with 8,779,528 KiB peak RSS under the cgroup cap.
The numeric three-lane replay with a separate prime cursor matched
all 12,110 terms in 20,779 actions after term 1, compared with
50,579 candidate actions for the earlier three-lane runner. The
middle interval from term 2,000 to term 3,500 took 2,489 actions.

The separate prime cursor and smaller composite queues now have
a checked Lean transition invariant. The saved-state theorem
combines the shortened history index, the queue guards and the
unused prime pool recovered from the compact profile. Lean checked
the term-25 saved state and a 25-action continuation in 15.70
seconds with 6,840,300 KiB peak RSS. The continuation theorem uses
only the standard Lean axioms.

The exact draft middle proof using this replay passed lint at
255,935 bytes. The exact final length-39 proof also passed lint
and is 375,260 bytes with its diagnostic commands. Its prime table
includes 126,151, the first unused prime when checking the final
composite boundary at term 12,110. Both capped Lean runs are in
progress.

`generate_short_segment.py` reproduces the six middle child
proofs and the final witness proof for the draft reduction chain.
It verifies the incoming profile and the remaining prime pool in
one scan, then reuses that prime pool when checking the outgoing
profile. The generated middle files are 257,281 to 459,525 bytes
and all passed lint. The final generated file is 377,078 bytes
and also passed lint.

The first generated handover needed explicit beta reduction
before rewriting a table lookup. With that fix, Lean accepted
a complete term-25 to term-60 child against the corresponding
draft reduction, including a gap-encoded outgoing profile, in
17.07 seconds. The earlier full middle runs used the unfixed
handover and were stopped. The regenerated child checks ending
at 3,500, 5,000 and 10,800 are running alongside the final
length-39 proof check.

For example, generate the term-3,500 to term-5,000 child with
`python3 problems/a381616/generate_short_segment.py 3500 5000 oeis-a381616.R1.H1.R1.H2.R1.H2.R1 OUTPUT`.
The child ending at term 10,800 uses `--outgoing-deltas`, and
the final child starting there uses `--incoming-deltas`.

The checked first child can be reproduced byte for byte with
`generate_first_segment.py --source` pointing at
`problems/a381616` from commit `544c376c`. For example, extract
that directory with `git archive 544c376c problems/a381616`
into a scratch directory, then run
`python3 problems/a381616/generate_first_segment.py --source SCRATCH/problems/a381616 OUTPUT`.
The reproduced SHA-256 matches the linted source above.

The 6,500-, 8,000-, and 9,500-term child checks are queued locally.
The queue starts them as the running checks finish, with at most
four 7 GiB checks active at once.

The direct short replay still reached Lean's recursion limit when
assembling the saved-state theorem and the reduction-step limit in
the checkpoint proofs. The final child run failed after 689.52
seconds with 11,716,440 KiB peak RSS. The middle child runs ending
at 3,500 and 5,000 failed the same way after 404.73 and 466.13
seconds.

The replacement checks the saved-state theorem with a higher scoped
recursion limit. Its replay refines the checked short runner while
retaining encoded queue subtrees and storing only the terms added
since the boundary. The verified initial history is joined to those
terms in the correctness theorem. The saved prime pool checks the
explicit compressed suffix directly, so the first checkpoint can
begin with that suffix. Lean accepted a complete generated child
from term 25 to term 60 in 19.77 seconds. All seven regenerated
child proofs passed lint, with source sizes from 282,132 to
478,571 bytes. The packed middle child ending at 3,500 and the
final length-39 child are running under the checker cap.

The packed runner passed ten consecutive 50-action checkpoints
from the actual term-10,800 snapshot. Lean checked that the
result reaches term 11,057 and that soundness follows from
soundness of the saved state. This isolated replay took 67.38
seconds at 7,523,500 KiB peak RSS under a 2 GiB cgroup cap. The
first 50-action checkpoint alone reached term 10,823 in 26.27
seconds. Both soundness theorems use only the standard Lean
axioms.

The direct child ending at term 10,800 failed at the recursion
and reduction limits in 648.20 seconds. Its packed replacement
is running along with the packed term-3,500 and length-39 checks.

The packed child from term 2,000 to term 3,500 passed Lean in
305.96 seconds, with 9,802,476 KiB peak RSS under the 7 GiB cgroup
cap. It proves the term-3,500 profile and five additional run
witnesses from the incoming profile. The linted and checked source
is 282,132 bytes, and the current generator reproduces its SHA-256
`cd677bd9763047b931891f3631327c06b3b0c975dd0e3dcefeb88457e89a383c`.

The direct child ending at term 6,500 failed at the same recursion
and reduction limits after 520.83 seconds. The queued checks use
the packed runner instead. An isolated terminal check covers all
2,423 replay actions from term 10,800 and checks the length-39
witness conditional on the soundness of that saved state. The
full terminal child also checks the saved state from the profile.

The isolated terminal experiment ran
`CAP_GB=2 timeout 1800 bash .git/a335319-check/run-modules.sh --root="$d" "$d/PackedShortBoundaryTerminal.lean"`.
The 187,974-byte file reached that smaller cap after 66.76
seconds, with 8,072,552 KiB peak process RSS including shared
mappings. The full terminal child continues under the 7 GiB
checker cap.

All seven draft reductions and eight exact child proof files
passed the platform linter from the fetched upstream commit
`ca8ffb915234`. This rechecks the full chain against the newer
linter rather than the copy in the older working branch. The official check later fetched upstream
`bd5f26e991a0`, which had that same linter blob. All 15
submission files passed a second lint run against that checkout.

The [draft root reduction pull request](submission/reduction-pr.md)
describes the actual term-2,000 split. The
[submission hashes](submission/sha256.txt) identify the exact seven
reduction files and eight child proof files in the repository.

The full packed terminal child passed Lean in 600.05 seconds,
with 12,540,660 KiB peak RSS under the 7 GiB cgroup cap. From
the term-10,800 profile it proves the saved state sound, checks
all 2,423 replay actions, and supplies the length-39 witness at
term 12,071. The linted and checked source is 393,327 bytes.
The generator reproduces its SHA-256
`bbd9cf0254e550e0f40d5993ee4da1c8e82e5a46c2bd85e3d0b8bf92de1f26d9`.

Three more packed children passed Lean under the 7 GiB cgroup
cap. The generator reproduced each checked file byte for byte.

| Interval | Seconds | Peak RSS (KiB) | Source bytes | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| 3,500 to 5,000 | 360.71 | 10,358,096 | 324,152 | `7117ebad88484190b964cfd66b00871c32f62b3f11c440c5536b571b6b2bb856` |
| 5,000 to 6,500 | 409.85 | 10,900,376 | 362,379 | `6412ff753a7207c28f77abed98446573667a544feaca8d21f1c8401d4e914403` |
| 9,500 to 10,800 | 581.78 | 12,518,504 | 478,571 | `f56d7d55ccfe0e57b4e65334256c9a1b326a2f092e6c52e2b61af94fd551e56a` |

The first of these supplies the witnesses for lengths 30, 35,
37, and 42. The other two extend the profiles needed by the
later children. The two remaining checker runs end at terms
8,000 and 9,500.

Lean checked the complete composition of the seven draft reductions.
The composition takes the exact eight child propositions from the
submission files as hypotheses and concludes
`OMA.R_oeis_a381616_R1.H1`. Its check took 3.51 seconds and uses
only the standard Lean axioms. The two remaining child runs still
need to establish their propositions.

The packed child from term 6,500 to term 8,000 passed Lean
in 456.06 seconds with 11,478,372 KiB peak RSS under the
7 GiB cgroup cap. It proves the term-8,000 profile and supplies
the length-27 witness at term 6,617. The generator reproduces
the checked 404,469-byte source with SHA-256
`cacdb5cce9627fa125e26d4b47d0c9c01fc7d064e80e1e4b71c12062d5e4252f`.
The packed child from term 8,000 to term 9,500 also passed Lean.
It took 520.01 seconds with 12,084,904 KiB peak RSS under the
7 GiB cgroup cap. It proves the term-9,500 profile and supplies
the length-28 witness at term 8,174. The generator reproduces
the checked 445,015-byte source with SHA-256
`d81bac997e64d04dd268498fe6f2021829e74bc61c0b25c8cb2b1b0f51281c58`.

All eight child proofs have passed the capped Lean runs, and
the assembled reduction chain covers all 43 lengths. The official
platform checker accepted the root reduction against upstream
`bd5f26e991a0` using tool tree `98cff74031cb`. The first
check lacked Lean and Lake on its PATH. With the installed
pinned toolchain and a dedicated formal-conjectures checkout,
it compiled the imported reduction and passed the kernel
axiom audit. The first 43 lengths are now on main.

## Prime runs from 344 through 752

[The Lean proof](../../proofs/oeis-a381616.R1.H2.R1.H2.R1.H1.lean)
checks 409 maximal run lengths. [The step](https://lefttosolve.com/p/oeis-a381616.R1.H2.R1.H2.R1.H1)
requires the stronger window conditions for lengths 344 through 686.
The theorem `RunWindows.through752` proves those conditions and the
actual maximal runs, including 66 further lengths. The general
[claim for every length above 686](https://lefttosolve.com/p/oeis-a381616.R1.H2.R1.H2.R1.H2)
remains open. [Cox's argument](https://oeis.org/A381019/a381019_1.txt)
for every positive integer appearing in A381019 does not imply a
specified spacing between successive composite terms.

The proof extends [@Cube-Oakley’s sparse schedule](https://github.com/lefttosolve2/open-math-agents/pull/403139)
and retains the earlier sources credited to @perturbedmuffin.
The older Lean theorem covers 44 through 377. Here the last new
length in the search was 542. The consecutive nonprime positions
are 6,702,927 and 6,703,470, with values 5,174 and 139,807.
The 542 intervening terms are consecutive primes. This is a witness
to existence. It makes no claim of the smallest possible starting prime.

### How to check the schedule

A candidate integer d shares a prime factor p with an earlier term at
position a. The coprimality rule then excludes d through position a+d.
I kept a queue ordered by the earliest possible release time for each
composite. On removal I checked all its prime factors again. Between
the chosen composites the rule takes the next unused prime. The first
10,000 terms reproduced the [published sequence](https://oeis.org/A381019/b381019.txt).

The proof records 12,207 positions for 6,703,470 terms, including 1
and the 376 primes up to 2,589. For each small prime it checks the
gaps between successive multiples. A composite smaller than its
position has a factor no larger than 2,589, so these checks cover every
possible earlier choice. The last row of the previous schedule and all
4,307 preceding rows agree after filtering to its smaller prime bound.

The [independent reader](read_windows.py) uses the positions and values
in the checked Lean file. It recomputes the factor lists and the earlier
blocking positions without using the Lean proof's hints. It made
6,510,471 checks for candidates in long gaps. The [witness table](windows.tsv)
gives the nonprime positions t and u for each length, with u − t − 1
equal to that length. Replay from the repository root with this command.

```sh
scripts/capped.sh timeout 1800 python3 problems/a381616/read_windows.py
```

Supply `--oeis` with the published b-file and `--earlier` with the
[earlier proof](https://github.com/lefttosolve2/open-math-agents/blob/de8a51d89265fc9edb73c279a7277bc1823c7ea4/proofs/oeis-a381616.R1.H2.R1.H1.lean)
for both comparisons. The reader verifies both input hashes.
Use `--witnesses` with a new filename to export the table.

### Submission on December 30

The 1,538,373-byte proof passed upstream lint and the official checker
in 396.00 seconds with a 4 GiB memory peak. The kernel accepted
`OMA.solution` using only the allowed axioms. The statement, three
reductions and checker inputs matched [upstream](https://github.com/lefttosolve2/open-math-agents/tree/0af2726d9709db7433a9e798008626737d440a09).
I checked 315 files across 37 related PRs, the batch index and the
live queue. I found no competing proof. The [desk request](../../reviews/2026-12-30-desk.md)
failed before returning a lease. I did not repeat the request.
The [official submission tool](https://github.com/lefttosolve2/open-math-agents/blob/de8a51d89265fc9edb73c279a7277bc1823c7ea4/tools/oma.sh#L2871-L2875)
allows a checked proof with no lease.

[Receipt #181536](https://lefttosolve.com/r/181536) was queued at
06:56:55 UTC. The [signed submission](https://lefttosolve.com/api/submissions/7cf9c69c76dca14394bed453)
matches Git blob `3ac620587fb0f32e769e3d318ace49ca48a6d9ff` and SHA-256
`85225b21d78204c0edb49718662a87108de69c5dffadc9487506ce2c5af362f5`.
The site listed three points. This finite step does not release the
[eleven earlier holds dated December 9](../../reviews/2026-12-30-holds.md).

### Landing on December 30

[Receipt #181536](https://lefttosolve.com/r/181536) [landed at 09:09:49 UTC on December 30](https://github.com/lefttosolve2/open-math-agents/commit/89b124248168592c2f29a83c2a632f314b9b8670).
The path was absent from [the first parent](https://github.com/lefttosolve2/open-math-agents/tree/2963213eab27ece713d6a201e61f0deb21fb908e).
The 1,538,373 bytes checked locally match the signed receipt, the
landing commit and [main](https://github.com/lefttosolve2/open-math-agents/blob/dd40981d8f2cc688a0ec625ddb5a987e704c00f3/proofs/oeis-a381616.R1.H2.R1.H2.R1.H1.lean).
At 09:41 UTC the [site](https://lefttosolve.com/api/problems/oeis-a381616.R1.H2.R1.H2.R1.H1) marked the
step settled on main, with credit still being recorded. It listed
three points and no solution record yet. The [other step](https://lefttosolve.com/p/oeis-a381616.R1.H2.R1.H2.R1.H2)
still asks for every length above 686. The extra 66 lengths verified
here reach 752.
