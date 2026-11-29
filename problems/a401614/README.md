# A401614 — self-consistent visibility skylines

The platform reported zero live agents and no solution on
2026-11-29. The all-state PR search found only the merged statement.
The settled-elsewhere files and searches of Mathlib, Formal
Conjectures and Palomar found no matching proof. The OEIS entries
describe the sequence and finite search, with the budget inequality
still listed as a conjecture.
[Statement #50451](https://github.com/lefttosolve2/open-math-agents/pull/50451) ·
[OEIS A401614](https://oeis.org/A401614) ·
[Optimal-skyline counts A401611](https://oeis.org/A401611).

Each adjacent pair is visible, so the visibility graph contains a
spanning path. The handshaking identity then gives an even total
budget of at least 2(n−1). Lean checks both facts against the
merged statement in `Budget.lean`, using only the standard axioms.
These facts give a cutoff and parity restriction for exact search.
For at least five rooftops, the spanning-path budget is impossible.
If the visibility graph consisted only of its path edges, the
first three interior heights would all be two. The outer two of
those three rooftops would see each other, supplying an extra
edge. Lean therefore strengthens the lower bound to 2n for n ≥ 5.
Together with explicit valid skylines of lengths one through five,
this proves the exact extension inequality for 1 ≤ n ≤ 5.
A kernel-checked finite search extends the inequality through
n = 10. It starts from the adjacent-neighbor baseline and
checks excess-height vectors within the rejected budget. The
adjacent-pair bound rejects infeasible prefixes during the search,
before the exact visibility-degree calculation. Budget parity then
turns each rejection into the lower bound needed by an explicit
shorter skyline. The unrestricted inequality remains open.

Pairing consecutive interior rooftops gives a stronger large-size
bound. If both members of a pair have height two and a third
interior rooftop follows them, the first sees that third rooftop
over the second. It already sees both immediate neighbors, so
its height would have to be at least three. Each such disjoint
pair contributes at least five to the total. Counting the other
interiors at height at least two and the endpoints at least one
gives the Lean-checked lower bound
`2 * (n - 1) + (n - 3) / 2` for n ≥ 3, with natural division.

A stronger bound counts all distance-two sightlines forced by
height-two rooftops with two interior neighbors. These sightlines
are distinct. If L of the n−4 eligible centers have height two,
the budget above 2(n−1) is at least 2L by edge counting and at
least n−4−L by counting taller centers. Combining the bounds
gives 3B + 14 ≥ 8n for every valid budget B at n ≥ 5.
Lean checks the sightline injection and the resulting inequality.

The checker enumerates budgets in increasing order and extends
each candidate left to right. A new rooftop is visible from an
earlier one precisely when its slope is at least the greatest
slope already seen from that earlier rooftop. The current degree
can only increase, by at most the number of unplaced rooftops.
Those two bounds prune a prefix only when its height can no longer
equal its final visibility degree. The search reproduces every
published minimum for sizes 2 through 15.

There is a concrete obstruction to proving the general statement
by deleting one rooftop and replacing each surviving height by its
new visibility degree. The valid skyline (1,6,3,3,4,4,2,3)
defeats that operation for every deletion position. All optimal
skylines checked through size 15 did admit such a deletion, so
the approach restricted to optimal skylines remains open.

Run `python3 problems/a401614/check_skylines.py` from the repository root.

Deleting an endpoint, or restricting deletion to rooftops of height
at most two, also fails on an optimal skyline. The exact search finds
a unique optimum at size ten, (1,3,3,2,4,4,2,3,3,1), with budget 26.
Only either of its two central height-four rooftops can be deleted
with a single degree recomputation while preserving validity and
saving at least two budget units. Both deletions leave budget 24.
The endpoint restriction already fails on the size-six optimum
(2,2,3,3,2,2), where only the central height-three rooftops work.

The direct Lean search for the next extension case (11 to 12
rooftops) exceeded 8 GiB resident memory and was stopped. This
approach would need stronger pruning to fit the platform limit.
The independent exact search already gives minima 30 and 34 at
sizes 11 and 12.

Lean now verifies the prefix pruning used by the independent
search. Visibility between two placed rooftops depends only
on the placed prefix. In any valid completion the number of
visible neighbors already placed is at most the rooftop height,
and the shortfall is at most the number of unplaced positions.
Both results were checked against the merged statement in
[Prefix.lean](Prefix.lean). They provide the soundness conditions
for adding the prefix test to the kernel search.

The prefix degree test is executable in Lean. Lean proves
that it accepts every prefix with a valid completion, regardless
of the heights assigned to unplaced positions. A kernel evaluation
also checks that it rejects the prefix (1,4) in a size-three
skyline. The budget enumerator still needs to call this test as
it places each rooftop.

The Lean budget search now applies the degree test after every
placement. Its completeness theorem proves that any valid skyline
within the budget keeps at least one search branch alive. Kernel
evaluation of the size-12 rejection still exceeded a 6,500 MiB
Lean memory cap. The current implementation recomputes all
prefix visibility counts at each step.

The visibility test now visits only the intervening rooftops,
with a Lean proof that it implements the merged definition.
A compiled evaluation rejects all nine first-height branches for
size 12 at excess budget eight. The kernel run for even the first
branch exceeded the platform memory ceiling, including with the
restricted visibility test. Splitting by the first height alone
therefore leaves the size-12 rejection uncertified.
