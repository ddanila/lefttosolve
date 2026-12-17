# A261177 · Delacorte maxima on sides six through eight

**The side-six maximum is 21,350. Exactly 7,680 labelled boards attain it**, counting rotations and reflections separately. This is a computer-assisted result. The exhaustive argument is implemented twice, in [C++](six.cpp) and [Python](check.py). [Lean](Moments.lean) checks the general score identity used by both programs. The search itself is outside Lean.

[OEIS A261177](https://oeis.org/A261177) lists contest records and describes the terms beyond side five as conjectural. The [upstream R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/d58ce7cdbf5a3f664582840cdcfbef15bcd9790a/reductions/oeis-a261177.R1.lean) already contains the lower certificates, including `lower_6`. The [remaining H3](https://github.com/lefttosolve2/open-math-agents/blob/d58ce7cdbf5a3f664582840cdcfbef15bcd9790a/reductions/oeis-a261177.R1.H1.R1.lean) requires Lean upper bounds for sides five through eight. The [new exhaustive search](#exact-bounds-for-sides-seven-and-eight) matches the records on sides seven and eight as well.

One maximizing board returned by the search is

```text
30 12  8  9 35 18
16 17  3  5  4 28
22  1 19 23 13 33
21 25 29 31  2 10
14 26 11  7 34 32
36 20 27  6 15 24
```

## From pair distances to a budget of 32

Let $N=n^2$. If label $i$ occupies row $r$ and column $c$ starting at zero, put
$u_i=(2r-n+1,2c-n+1)$. Write $m_d=\lfloor N/d\rfloor$ and $U_d=\sum_{d\mid i}u_i$ with labels from 1 to $N$. The score $S$ sums the gcd times the squared distance in the original coordinates over unordered pairs. The centered totient formula used by @thehalvo on the Left to Solve desk gives

$$
4S=\sum_i w_i\|u_i\|^2 - \sum_{d\le N/2}\varphi(d)\|U_d\|^2,
\qquad w_i=\sum_{d\mid i,\ d\le N/2} m_d\varphi(d).
$$

Indeed $\gcd(i,j)=\sum_{d\mid i,\ d\mid j}\varphi(d)$. For each divisor the sum of squared distances is the number of vectors times the sum of squared lengths minus the squared length of their sum. Singletons contribute zero. Lean's `Delacorte.centered_score` proves the identity before dropping singleton terms, including the natural-number division by two in the original ordered sum.

For side six, subtract the following price from the radial contribution of each label, according to its seat. Every board pays exactly the same total, so we add it back once.

| Squared length | 2 | 10 | 18 | 26 | 34 | 50 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Price | 0 | 288 | 816 | 1,440 | 2,192 | 4,048 |

For $d=1,\ldots,7$, replace $\|U_d\|^2$ by its lower bound $2(m_d\bmod 2)$ because both coordinates of every vector are odd. Keep the remaining penalties exactly. The resulting expression splits into independent components if distinct components may reuse seats.

| Labels in component | Divisors charged | Upper bound after seat prices |
| --- | --- | ---: |
| 8, 16, 24, 32, 9, 18, 27, 36, 12 | 8, 9, 12, 16, 18 | 15,468 |
| 10, 20, 30, 15 | 10, 15 | 7,144 |
| 11, 22, 33 | 11 | 1,996 |
| 13, 26 | 13 | 852 |
| 14, 28 | 14 | 2,756 |
| 17, 34 | 17 | 1,140 |

Each remaining label is optimized independently by trying the 36 seats. Adding all bounds and the seat prices, then subtracting the parity penalties, gives **85,432**. Thus any board scoring at least 21,350 can lose at most $85432-4\cdot21350=32$ from these independent bounds. Every component loss and every extra penalty is nonnegative.

## Exhaustion

The C++ checker enumerates injective placements of each component of at most four labels. For the nine-label component it enumerates the multiples of 8 with 24 fixed, and the multiples of 9 with 36 fixed. In each table retain the maximum for each fixed position and all placements within 32 of that maximum. The middle triple 12, 24, 36 pays the penalty for 12 and adds only the radial contribution less price for label 12. The two endpoint labels have already paid. Maximizing the middle expression plus both conditional maxima gives the first table bound. The total loss is the sum of the middle loss and both conditional losses. Hence dropping a placement with any single loss above 32 is safe even if the maximizing placements overlap.

The final search joins the tables, rejecting overlapping seats and charging the remaining centroid penalties as their last labels arrive. Divisor 1 has sum zero. Labels 1, 19, 23, 29 and 31 have gcd 1 with every other label and can be assigned arbitrarily to the last five seats. The code checks the label partition and recomputes every surviving score by the original pair sum.

For symmetry, the vector of label 24 must satisfy $0<x\le y$ after a suitable square symmetry. The checker finds 16 completions and all tie the record. The separate Python run uses **all orientations** and finds 64 completions before permuting the five free labels. This gives $64\cdot5!=7680$ without assuming a common symmetry orbit size.

## Independent calculation

[check.py](check.py) uses a different search. For a label $i$, add every current table involving $i$ to obtain $F(i,z)$, where $z$ assigns the other seats in those tables. Replace them by $G(z)=\max_i F(i,z)$ over all seats, allowing collisions. Store the loss $G(z)-F(i,z)$. Repeating in reverse search order reduces all tables to constants. For any assignment, subtracting all stored losses restores the original priced expression by telescoping. In forward order each loss is available as soon as its label is placed. The checker enforces injectivity, the loss budget and the remaining centroid penalties, then evaluates the direct score of each survivor. The largest table has four indices. The integer arrays use signed 64-bit entries. Even summing absolute values of all terms for side six is below $10^8$ by $m_d\le36$, $\varphi(d)\le18$, $\|u_i\|^2\le50$ and the price table.

| Side | Maximum | Arrangements before free-label permutations |
| ---: | ---: | ---: |
| 2 | 10 | 4 |
| 3 | 180 | 16 |
| 4 | 1,392 | 64 |
| 5 | 6,149 | 96 |
| 6 | 21,350 | 64 |

## Upper bounds for larger boards

[bounds.py](bounds.py) verifies [integer prices](prices.json) in units of 1/10000. It groups seats by sorted absolute coordinates. Each group has a fixed multiplicity. For a given pair of such classes it enumerates the possible classes of their sum by varying the signs and order of the second vector. The smallest squared length of the sum is the squared distance between the sorted nonnegative representatives, by choosing opposite signs and matching the larger components.

For sides seven through thirteen keep all penalties for groups of two through five multiples. For smaller boards retain the cutoff of four used by the exhaustive search. Each group with four or five labels absorbs the penalty for its two even multiples. Form the incidence graph of labels and the remaining groups. The verifier checks it is a forest. For each subtree the table fixes the parent label's seat class and maximizes over its descendants. Distinct children can be oriented independently about the parent because collisions are allowed and a square symmetry can send a representative of its class to any specified seat in that class. For a group of four or five, first sum the even and odd multiples separately and charge the nested penalty on the even pair. In a group of five, the odd side contains three labels. When the parent belongs to that triple, combine its two partners first so the parent seat remains fixed. Then minimize the length of the sum of the two resulting vectors. Summing the component maxima, restoring the fixed prices and deducting the unused parity bounds gives the following ceilings after division by four and rounding down.

| Side | Record | Radial sorting with parity alone | With prices | Gap |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 57,192 | 57,400 | 57,242 | 50 |
| 8 | 137,617 | 138,004 | 137,672 | 55 |
| 9 | 298,864 | 299,686 | 299,092 | 228 |
| 10 | 593,378 | 594,674 | 593,608 | 230 |
| 11 | 1,101,739 | 1,104,084 | 1,102,254 | 515 |
| 12 | 1,936,342 | 1,940,064 | 1,937,052 | 710 |
| 13 | 3,216,080 | 3,221,808 | 3,217,704 | 1,624 |

[check_bounds.py](check_bounds.py) checks every component maximum on sides seven and eight by retaining both signed coordinates through every addition. It uses the same component decomposition and prices. Both calculations allow seat reuse, so neither establishes that a board attains the ceiling.

[optimize.py](optimize.py) optionally generates prices by linear programming. A maximizing placement for each component supplies a constraint on its maximum as a function of prices. The exact verifier recomputes all maxima from the rounded prices, so the validity of the bounds is independent of convergence or numerical tolerances.

## Exact bounds for sides seven and eight

[seats.py](seats.py) gives computer-assisted upper bounds of **57,192**
and **137,617** respectively. Both match the Lean lower certificates
`lower_7` and `lower_8` in [upstream R1](https://github.com/lefttosolve2/open-math-agents/blob/2d7e08e8f496e94fa5c41b790fac2a1101818efc/reductions/oeis-a261177.R1.lean).
I also recomputed both lower scores from the original pair sum.
The Lean [normalization](../../proofs/oeis-a261177.R1.H1.R1.H3.R1.H1.lean)
rewrites the exact upstream objective using the position of each label
and drops every divisor with fewer than two multiples.
The [remaining packing bound](../../reductions/oeis-a261177.R1.H1.R1.H3.R1.lean)
for sides five to eight still needs a Lean proof. The Python exhaustion
is separate from that proof.

### Retaining individual squares

Counting how many seats are used in each symmetry class did not suffice.
Both boards admitted ties at the old price ceilings under those counts.
Instead the program uses the full signed coordinate pair, with a bit
for each occupied seat. A second set of masks records which seats hold
multiples of each divisor with at least six multiples, except divisor one.
Its centroid on a complete board is zero. When the last component
containing a multiple arrives, subtract the squared centroid penalty
less the parity minimum already charged, then forget that divisor's mask.

For each partial vector sum store the best relaxed net score B, allowing
collisions, and a table of losses for disjoint assignments. For a fixed
mask tuple only the smallest loss matters. The tuple and vector sum
determine all future interactions. Combining entries with maxima A and B
and losses u and v into a state with maximum C and penalty P gives loss

    u + v + (C − (A + B − P)).

The parenthesized term is nonnegative by the definition of C. This also
holds when the parent maximum uses a collision. Thus a partial loss above
the entire budget can never lead to a record. The first root is placed
in one closed octant by a symmetry of the square. No reflection or
rotation of an individual subtree is assumed after its seats are fixed.

The code checks the label partition and every divisor group. It verifies
that each late penalty is charged precisely when its final label arrives
and that the relaxed maxima agree with the orbit calculation. After all
constrained labels have been placed, the remaining labels are 1 and
primes above half the board size. They have identical radial weights and
no further penalties, so the final loss depends only on the unused seats.

| Side | Relaxed ceiling | Budget in four times the score | Masks before free labels | Minimum total loss | Upper bound |
| --- | ---: | ---: | ---: | ---: | ---: |
| 7 | 57,242 | 200 | 18 | 200 | 57,192 |
| 8 | 137,672 | 220 | 135 | 220 | 137,617 |

At the optimum there are three final occupied-seat masks for side seven
and one for side eight in this orientation. These counts do not count
labelled boards. A second side-seven run reversed the child order, used
the opposite octant, swapped the joins at 11 and 14, and excluded every
loss at most 196. That is enough to exclude any strict improvement.

## Checking the Lean reduction

The initial official checker runs for the new reduction hit the 7 GiB
scope limit while building upstream R1 (blob `1bdcdf7933`), before
checking the new theorem. The command was
`scripts/capped.sh bash tools/check.sh reductions/oeis-a261177.R1.H1.R1.H3.R1.lean red.json`
in the staged project with three Lean workers, then one. The measured
peak was 7,516,192,768 bytes in each scope. A third attempt
with one worker, synchronous elaboration and immediate memory purging
also hit the 7 GiB limit during the build.

To isolate the cost of the unchanged upstream library, we ran
`CAP_GB=16 scripts/capped.sh lake build OMAReductions.R_oeis_a261177_R1`
in the staged formal-conjectures project with
`weakLeanArgs = ["-DElab.async=false", "-j1"]` and
`MIMALLOC_PURGE_DELAY=0`. That exploratory build peaked at 8,557,883,392
bytes. Lake reused this import for the official 7 GiB checks. The
[reduction](../../reductions/oeis-a261177.R1.H1.R1.H3.R1.lean) and
[normalization proof](../../proofs/oeis-a261177.R1.H1.R1.H3.R1.H1.lean)
passed the guard and kernel audit with scope peaks of 858,611,712 and
859,111,424 bytes respectively. H2 still requires formalizing the search.

## Reproduction

Run from the repository root, one job at a time. The Python cross-check needs NumPy. The price verifier uses the standard library only. The optional generator needs SciPy.

```sh
scripts/capped.sh g++ -O3 -std=c++20 -Wall -Wextra -Werror problems/a261177/six.cpp -o .oma/six
scripts/capped.sh .oma/six
scripts/capped.sh python3 problems/a261177/check.py
scripts/capped.sh python3 problems/a261177/bounds.py
scripts/capped.sh python3 problems/a261177/check_bounds.py
scripts/capped.sh python3 problems/a261177/seats.py
```

Run `lake env lean -j4 /absolute/path/to/problems/a261177/Moments.lean` under the same cap in the Lean 4.33.1 mathlib environment. The axiom report for `centered_score` lists only `propext`, `Classical.choice` and `Quot.sound`.

## Last disjoint join and unused seats

[Join.lean](Join.lean) checks a join by comparing each disjoint pair
within the budget with an output row of no greater loss. Its coverage
invariant only requires a representative for each feasible input mask
within budget. Replacing a placement by a cheaper row with the same mask
preserves the overlap test, the next mask and the penalty. The penalty
is nonnegative, so both children of any placement within budget also
fall within budget.

[Terminal.lean.inc](Terminal.lean.inc) records the inputs to the last
join before assigning the free labels. Each packed mask has the occupied
seats in the low field. The field starting at bit 294 for side seven or
bit 576 for side eight contains the positions of even labels. These
are the final unpaid divisor groups. The checker recomputes their
squared vector sums, discards the high fields and checks the resulting
losses against the terminal table. There is no parity correction for
either group since their sizes are 24 and 32.

| Side | Left rows | Right rows | Output masks | Minimum loss including unused seats |
| --- | ---: | ---: | ---: | ---: |
| 7 | 488 | 21 | 18 | 200 |
| 8 | 892 | 12 | 135 | 220 |

The final score bounds are conditional on coverage of the input tables
and the score accounting inequality. In particular these checks do not
certify the earlier component searches or the prices. In the original order the intermediate
table after roots 9 and 11 on side seven had 2,617,576 rows. Even one
byte per row would exceed the file limit.

The first combined check, run with
`scripts/capped.sh lake env lean -j2 -DautoImplicit=false All.lean`,
terminated after 92 seconds under the 7 GiB limit. The last observed
scope peak was 6,824,140,800 bytes. The revised generator groups at most
96 left rows per theorem and combines the checks with `join_append`.

The combined file is 258,448 bytes. Lean 4.33.1 verified both
`Delacorte.packed7` and `Delacorte.packed8` with only `propext` and
`Quot.sound`. Reproduce from the repository root with the cached toolchain
on PATH and the corresponding Mathlib checkout.

```sh
scripts/capped.sh python3 problems/a261177/seats.py --lean .oma/terminal.inc
cmp .oma/terminal.inc problems/a261177/Terminal.lean.inc
cat problems/a261177/Join.lean .oma/terminal.inc >.oma/All.lean
root=$PWD
cd "${XDG_CACHE_HOME:-$HOME/.cache}/lefttosolve-lean/mathlib"
"$root/scripts/capped.sh" lake env lean -j1 -DElab.async=false -DautoImplicit=false "$root/.oma/All.lean"
```

## Earlier penalties and remaining seats

Side seven now joins 8 immediately after 9, then 14 and 6 before 11.
This charges the penalties for divisors 8 and 6 before the large join
with 11. Side eight visits 35 before 7. The checks on the final owner
of each divisor are unchanged.

Run `scripts/capped.sh python3 problems/a261177/seats.py --strict`
to search only for scores strictly above the records. The objective
is four times an integer, so the loss budgets drop from 200 and 220
to 196 and 216. At budget 196 the original order on side seven
reached 2,190,033 rows. Changing only the order gave 160,633.

The strict search also precomputes a mask for every suffix of the
component order and each remaining budget. Take the union of all seats
covered by any affordable row of any remaining component, including
singleton options at the adjusted rents for free labels. Every seat
outside this union must already be occupied. This test ignores conflicts
and future penalties, so it can retain impossible completions. It is
safe to discard a placement when even this union misses an unfilled seat.

With both changes the maximum numbers of rows after a join were 153,249
and 178,343 respectively. Both final tables were empty. These figures
refer to the joined tables, excluding temporary component calculations.
The unit test `python3 problems/a261177/test_seats.py` compares the mask
calculation with direct per-seat enumeration on a small example.

Running the full search with the new order generated the identical
terminal certificate. The side-seven peak fell from 2,617,576 to 225,954
rows at budget 200. The side-eight peak stayed at 222,491 at budget 220.

[Suffix.lean](Suffix.lean) proves the necessary mask inclusion and its
preservation when a cheaper representative replaces an occupied mask.
The proof assumes each vacant seat can be supplied within the remaining
budget. The axiom report for `Delacorte.Suffix.cheaper` lists only
`propext` and `Quot.sound`. Formal verification of the full search
still requires deriving this premise from board coverage and proving
that the earlier tables cover all relevant placements.

## Minimum cost of compatible rows

After the seat test, the strict search asks how much each remaining
component must lose to avoid the seats already taken. Sum the minima.
A completion has to pay at least this much, even if the cheapest rows
collide with one another. Discard the partial placement if this sum
exceeds the remaining budget.

For each component, sort rows by loss and keep the first occurrence of
each seat mask, ignoring deferred fields. Index up to 512 distinct masks.
Each byte of occupied seats selects a bitmap of conflicting rows. The
first surviving row has minimum compatible loss. If none survives, use
the last indexed loss when the index is full, since omitted masks cost
at least that much. Otherwise use one more than the entire budget.

The strict run retained at most 81,996 rows on side seven and 54,268 on
side eight after filtering each join. These counts exclude the temporary
table before filtering. Both final tables were empty, giving the same
upper bounds of 57,192 and 137,617. The small tests compare the lookup
with enumeration on all 512 patterns of nine seats and check the sum
against a shared budget.

[Compatible.lean](Compatible.lean) proves that a feasible completion
survives this sum test, including after replacing a prefix by a cheaper
one. It assumes each chosen row either costs at least the fallback or
has an indexed representative of equal or lower cost on the same seats.

### Byte lookup for compatible costs

[Bitmap.lean](Bitmap.lean) verifies the byte lookup used by
`compatible_cost`. Combining occupied seats by bitwise OR combines
their conflict masks by OR. The theorem `extend_table` justifies
doubling each table by adding one seat at a time. The theorem
`lookup_eq` proves that looking up successive bytes recovers exactly
the blocked rows, provided the bytes cover every occupied bit.

When prices are sorted and no price exceeds the fallback, the first
unblocked row gives the same cost as the recursive minimum.
`bitmap_survives` applies this result to the budget test. Two kernel
examples exercise a cross-byte conflict and an exhausted table.
Compile Compatible.lean as module Compatible before checking Bitmap.lean.

[Prefix.lean](Prefix.lean) constructs the index from component rows.
It drops over-budget rows, masks off deferred fields and sorts by cost.
After retaining a row it removes all later copies of its seat mask.
With capacity 512 use `extra = 511`. The last retained price is a lower
bound on omitted prices when the index fills. Otherwise the fallback
is one above budget. Ties may be ordered differently from Python.

The theorem `table_survives` proves that pruning preserves a feasible
selection of input rows without assuming a sorted or covering index.
Two kernel examples test duplicate projected masks at the cutoff and
a table with spare capacity. Compile Bitmap.lean as module Bitmap first.

The remaining upper bound needs a proof that the board enumeration
and earlier joins supply rows for every feasible board, followed by
verification of the concrete search.

[Prune.lean](Prune.lean) connects this test to the joins. After pruning,
a table need only cover states that can still fit one compatible choice
from each remaining group within budget. The theorem `step_sound`
moves one group into the join. Any completion after that join was
also affordable before it, since the newly charged penalty is
nonnegative and clearing settled fields preserves the seat bits.
The checked join and price filter therefore preserve this weaker
coverage invariant. Compile Join.lean and Prefix.lean as modules first.

[Strict.lean](Strict.lean) adds the required-seat filter. Compile
Suffix.lean and Prune.lean as modules first. Theorem `strict_step`
preserves coverage through both tests. Before the join, an empty seat
either belongs to the group about to be purchased or has a witness
in the remaining suffix. The latter witness stays affordable because
the earlier residual budget is at least as large. Lean applies the
seat filter after the price filter on the same rows. Both predicates
depend only on the row and fixed suffix data.

At the end, `strict_final` uses each unoccupied seat's contribution to
the unused rent sum as its individual affordability witness. Thus a
placement beating the budget cannot have been discarded. The two-seat
kernel example checks that identical masks can have different outcomes
when their remaining budgets differ.

These lemmas verify the abstract filters. A full certificate still needs
the board-to-component construction and concrete join and terminal
checks. The current join checker requires an output row for each
affordable disjoint pair before either filter is applied.

### Component coverage

[Component.lean](Component.lean) imports Join.lean. Each vector bucket
stores a signed upper bound and rows of mask losses. A collision can
make the bound unattainable. The invariant still requires a row for
every placement within budget of that bound.

* `leaf_sound` starts with each allowed cell's original index, packed
  tag and weighted squared norm minus rent.
* `pair_sound` checks the extra loss between the output bound and the
  sum of the input bounds after charges. It must be nonnegative. It
  adds to the two input losses, so a gap above budget allows the checker
  to skip the mask product. Vector addition gives the merge key.
  A constant key and a charge on the sum implement paired closure.
* `close_sound` pairs with the empty placement and forgets the vector.
  It proves the score bound and supplies the `Covers` predicate expected
  by the subsequent seat joins.

Three kernel examples use a relaxed score of −2 and attainable score
of −4. Omitting the sole disjoint mask fails at budget two and passes
at budget one.

The concrete proof must still derive allowed cells, tags and charges
from the board and divisor trees,
connect scores to the objective and replay the actual certificates.

### From upstream scores to the normalized search

[Symmetry.lean](Symmetry.lean) imports the upstream statement module
and Moments.lean. Reflect either axis to make the chosen label's two
centered coordinates nonnegative, then swap axes if needed. Reindexing
both sums by this permutation preserves every pair distance and the
upstream score. This proves the first-root restriction in seats.py.

The theorem `exact_score` identifies the divisor score with four times
the upstream value. The remaining normalized inequalities for the two
large searches are therefore strict bounds of 228772 on side seven
(label 9) and 550472 on side eight (label 12). The theorems `seven`
and `eight` take those inequalities as hypotheses. Neither depends on
the conjecture in the imported statement. H3 also requires sides five
and six.

### Radial weights and penalties

[Radial.lean](Radial.lean) imports Symmetry.lean. The label permutation
maps cells carrying multiples of d bijectively to the first ⌊n²/d⌋
positive multiples. Thus every divisor above n²/2 contributes a
singleton moment of zero. Theorem `collect` exchanges the remaining
sums to recover the weights in bounds.py.

Theorem `priced_score` proves the exact score identity with arbitrary
signed seat prices. On an even board each centered coordinate is odd,
so the two coordinate sums of any odd number of cells have squares
at least one each. Theorem `relaxed_score` keeps any chosen subset of
divisor charges exact and uses this parity bound for the rest. Include
deferred charges in the exact subset when replaying the strict search.

### Concrete component schedules

[Forest.lean](Forest.lean) imports Radial.lean. Run
`python3 problems/a261177/forest.py` to regenerate the two data
definitions from the Board trees and the root and finish orders in
seats.py. Each block lists its labels, local charges and deferred
charges settled at that step.

The kernel checks `seven_valid` and `eight_valid` verify permutations
of all labels and all active divisors, counting divisor one separately.
Every local charge has all its multiples inside its block. Each
deferred charge is settled at the first step containing all its
multiples in the accumulated prefix.

Given the priced radial contribution of each label, `forest_score`
rewrites four times the upstream value as the block subtotals plus
free contributions, minus the divisor-one charge, plus total rent.
The partition check does not verify how each block produces its
mask table. The internal tree calculations and concrete joins still
need certificates.
