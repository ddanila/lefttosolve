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
