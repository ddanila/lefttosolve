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

## Four-step invariant

At iteration 249, sixteen ants in four overlapping unit squares
form a closed periodic subsystem. In each phase the subsystem
occupies exactly the same set of cells and contains an opposite-sex
pair. There are no assumptions on the remaining ants or eggs.
At each occupied cell the global rule flips the color once,
irrespective of how many additional ants arrive or depart. The
chosen ants therefore see the same colors as in the isolated
four-step calculation and move to the next phase. The fourth
step restores both the chosen ant states and the local colors.

The checker prints the initial chosen ants and the four mating
sites and verifies movement, occupancy and mating for all phases.
Induction gives mating forever from iteration 249. The finite
prefix supplies the events from iteration 156 through 248 and
the number of earlier events. This proves the proposed route
for the literal simulator, with no unbounded simulation needed.
The remaining work is to formalize the simulator and this
invariant and run the official checker.

The Lean draft states the conjecture using `Nat.nth` of the
mating predicate. `Proof.lean` verifies the four-phase induction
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
`Cycle.lean` verifies the four explicit phases in the kernel, including
the movement, coverage and mating checks. `Count.lean` proves the
offset-one formula from three concrete checks: 27 events before 156,
mating in the 93 subsequent iterations before 249, and cycle entry.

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
