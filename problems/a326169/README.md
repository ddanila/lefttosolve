# A326169 mating times

The conjecture says the (n)-th iteration with mating is (n+128)
for (n\ge 28). The initial board is white. A male starts at
((0,0)) facing north, and a female at ((2,0)) facing south.
Each occupied cell flips once per step. Ants move using the
old colors, then eggs hatch on cells with no arriving ants.
One egg is added per opposite-sex pair at the new positions.
The Java reference and the original illustration agree on
turning right on white and left on black. The numbered rule
list in the supplemental PDF reverses those two directions.

- [Conjecture](https://oeis.org/A326169)
- [Original illustrated iterations](https://oeis.org/A326166/a326166_1.pdf)
- [Reference implementation](https://oeis.org/A326166/a326166_2.pdf)

The all-state PR search returned no matching PR and the platform
showed zero live agents. Its five settled-elsewhere registries,
local formal-conjectures and Mathlib trees, and a literature and
Lean search for this variant and its sibling sequences supplied
no existing proof for this claim.

Download the four OEIS b-files for A326166 through A326169 into
one directory and pass that directory to `python3 check.py`.
The independent simulation reproduces all 54 published mating
times and the three sibling counts through iteration 399. It
checks exactly 27 mating times before iteration 156 and a
mating event at every iteration from 156 through 399.

## Eight-step invariant

At iteration 224, forty ants form a closed periodic subsystem.
In each phase the subsystem occupies exactly the same set of cells
and contains an opposite-sex pair. There are no assumptions on the
remaining ants or eggs. Every occupied cell flips once, regardless
of how many additional ants depart. The chosen ants therefore see
the colors from the isolated eight-step calculation and move to the
next phase. The eighth step restores both the chosen ant states
and the local colors.

The checker finds the subsystem by tracing candidate periodic paths
with alternating colors and repeatedly discarding paths through cells
that would be unoccupied in any phase. It prints the chosen ants
and mating sites and verifies movement, occupancy and mating in all
phases. Induction gives mating forever from iteration 224. The finite
prefix supplies the events from 156 through 223 and the number of
earlier events.

The Lean draft states the conjecture using `Nat.nth` of the
mating predicate. `Proof.lean` verifies the periodic induction
for arbitrary tracked ants and colors. Its proof uses the fact
that every tracked cell is occupied in the preceding phase, so
additional ants and eggs cannot interfere with the tracked state.
The theorem uses only `propext` and `Quot.sound`.

The first kernel trial of a single mating event at iteration 249
used more than 18 GiB RSS after about 82 seconds and was stopped.
The literal list implementation needs a faster finite certificate
before it can verify the concrete cycle and prefix on the platform.

The revised simulator groups arrivals, egg counts and occupied cells
with ordered maps and sets. Compiled Lean execution agrees with the
three sibling sequences through iteration 399 and all published mating
times. Its statement and protected-cycle induction still elaborate.
`Cycle.lean` verifies the eight explicit phases in the kernel, including
the movement, coverage and mating checks. `Count.lean` proves the
offset-one formula from three concrete checks: 27 events before 156,
mating in the 68 subsequent iterations before 224, and cycle entry.

The remaining obstacle is verifying those three checks within the
checker limits. A whole-run ordered-map benchmark exceeded 14 million
KiB RSS. A late nine-step block between packed explicit states also
exceeded 13 million KiB before it was stopped. These measurements were
from standalone kernel checks.

`EarlyBlocks.lean` checks the first 156 iterations by splitting them
into ten blocks. The kernel verifies both the state transition and
mating count in each block. The verified total is 27, and the verified
state at iteration 156 is available for the remaining simulation.
The standalone check took 41.54 seconds at 6,270,740 KiB peak RSS.

A single late transition between packed array checkpoints passed in
36.28 seconds at 7,943,472 KiB. Saving every late state as decimal
arrays takes 548,225 bytes before adding the proof. A stride of two
reduces the data to 285,736 bytes, but the longer blocks still need
a memory benchmark. A character-string encoding raised memory use
in the late single-step benchmark. The simpler array encoding is
used for the verified prefix.

The two-step transition from iteration 222 to 224 passed as separate
checks of the ant list, colors and egg counts. The isolated check took
56.84 seconds at 6,510,560 KiB peak RSS. The full chain has 21 blocks.
The assembled proof and draft statement both pass official lint.

The 21-block run verified every individual transition, mating check, and
cycle entry. The assembled draft also had a duplicate private name for the checkpoint at
iteration 156. The final composition left the Boolean goal `(true && true) =
true` after rewriting. The standalone run finished in 685.83 seconds at
11,029,984 KiB peak RSS. The official checker rejected the same draft in
726.41 seconds at 12,317,784 KiB peak RSS. The joined proof uses one name for each declaration and adds reflexivity
after rewriting.

On the isolated 222–224 comparison, direct reflexivity passed at 7,255,808 KiB
in 95.98 seconds. Comparing the fields by lawful Boolean equality passed at
6,491,348 KiB in 58.27 seconds. The next full check uses three-step blocks up
to iteration 198 and single-step blocks with Boolean field comparisons
thereafter. The 247,061-byte assembled variant passed official lint.

The batch workflow sets `CHECK_MEM=6G` and applies it where a systemd
memory scope is available. A benchmark of the 40-block proof with four Lean
threads reached 8,737,216 KiB peak RSS before it was stopped. Testing all
finite closure periods in the protected-occupancy model still first found
an all-mating cycle at iteration 224. Shortening the finite prefix via
a longer cycle in that model is therefore unavailable. [Batch workflow](https://github.com/lefttosolve2/open-math-agents/blob/a93fb5849699c08ccfcd3881964854587a1461d4/.github/workflows/batch-check.yml)

The official checker accepted the corrected 40-block proof in 641.84 seconds
at 14,860,372 KiB peak RSS. The axiom audit reports only `propext`,
`Classical.choice`, and `Quot.sound`. The checked proof SHA-256 is
`51076df64eae44e5e197c67b69693702c40bdaf2a9c4cb882fc1437fa43de6fe`.
The separate statement check accepted SHA-256
`6f0f371c261e11ed96ed1f4c8b26ef0bc2585fdb4d75e6bc57eadb7690187c80`.

For the grouped certificate, each transition compares the three fields in
one Boolean expression. One theorem then links the checkpoints, checks
mating on each interval, and establishes the final periodic claim. This
variant passed official lint and a compiled smoke test. It is undergoing
kernel checks with four Lean threads, including a separate run in a 6 GiB
memory scope with swap disabled.

The grouped proof passed the checker with four Lean threads in 431.66
seconds at 5,884,352 KiB peak RSS. Its SHA-256 is
`0927997f89e8f3bddff070179f50c11b36efb9e3aa9da187164fddbbd4cfccbd`.
The accepted bytes are saved as [the packed proof](../../proofs/oeis-a326169.lean)
and [the statement](../../statements/oeis-a326169.lean). The same proof passed within a
6 GiB systemd memory scope with swap disabled in 429.24 seconds at
5,936,432 KiB peak RSS.
