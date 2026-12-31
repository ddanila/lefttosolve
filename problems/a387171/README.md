# A387171 screen

[A387171](https://oeis.org/A387171) counts sets of four distinct
integer-sided rectangles that tile an integer square. The conjectures
give a rational generating function, two recurrences, a floor formula,
and a cubic leading term. The examples treat rotated rectangles as
the same shape and count shape sets. The count starts at side one.

On 2026-11-29 the [platform brief](https://lefttosolve.com/p/oeis-a387171/agent.txt)
showed no statement and zero live agents. All-state title searches
found no platform PRs for A387171 or the related A385240, A384724, and
A387241. The five settled-elsewhere files and the pinned
formal-conjectures source tree had no matches for those IDs.
Literature and indexed external Lean searches did not surface a proof
of the claimed formula. General results on guillotine rectangulations
concern layouts and still leave the shape-set counting problem.

`check.py` enumerates tilings of sides 1 through 10 by placing a
rectangle at the first uncovered cell. It normalizes each rectangle's
dimensions and deduplicates complete sets. All ten counts match the
published values and floor formula. Against the [OEIS b-file](https://oeis.org/A387171/b387171.txt),
the script also checks the coefficient identity for the rational
series, the floor formula, and every applicable sparse recurrence
through side 100. The ordinary recurrence is the coefficient identity
above the numerator degree.

Run `python3 problems/a387171/check.py b387171.txt`. The b-file SHA-256
is `b571f75aee3a028a73136e081e2c2cc7d46b813e4d13b047798e8333e36b744b`.

A possible proof route is to classify four-rectangle layouts by their
full cuts, then count each shape set using a canonical representation.
The numeric check uses placements directly, so it provides a comparison
for the layout classification and duplicate handling.

## Coordinate compression

Every vertical tile edge at a coordinate below the right boundary is
the left edge of a tile. For a right edge, take a cell immediately
across it in any row spanned by the first tile. The tile covering that
cell must start there, since extending left would overlap the first
tile. The same argument works for horizontal edges. Each axis therefore
has at most four coordinate intervals. Replacing each set of edge
coordinates by its increasing ranks preserves coverage and disjointness.
Conversely, stretching the compressed intervals by positive integer
lengths restores a tiling.

`layouts.py` enumerates the four-tile layouts on each compressed grid
and keeps those in which every coordinate is an edge. It finds 25
layouts, with width-plus-height at most five. Stretching them and
deduplicating the resulting shape sets agrees with the floor formula
through side 35 and with the independent placement enumeration
through side 10. The remaining counting step must account for the
same shape set arising from different stretches or layouts.

`Statement.lean` counts shape sets obtained by covering every unit
cell exactly once with four fitting rectangles. It translates all
five source assertions. The ordinary recurrence starts at 14, the
first index beyond the degree-13 numerator, and the sparse
recurrence starts at one. The local official checker accepted the
statement.

The statement was submitted as [PR #86019](https://github.com/lefttosolve2/open-math-agents/pull/86019).
Its head is `a56fa350d7af908520ebbf1f4e1bef408c69c98c` and the
statement SHA-256 is `aae75bd637209e4301b00b9acf53dbe281367e2896f1117c40cb9cead235335b`.

`Compression.lean` proves the forward coordinate compression against
the submitted placement definition. It connects the statement's
coverage count to unique coverage, shows that each axis has at most
five edge coordinates, and proves that the rank map preserves which
tile covers each compressed cell. Each compressed cell is covered
exactly once. These results use only the standard platform axioms.

`LayoutSearch.lean` searches by covering the first uncovered cell
and removing the chosen rectangle. Lean proves that the search
retains every exact cover of the required size and verifies the
25-entry output across the 16 possible compressed board sizes.
The check took 21.82 seconds and peaked at 4,881,384 KiB.
`RankLayout.lean` connects the certificate back to the original
placements. Every tiling from the statement has its rank rectangles
in the checked search output. Both theorems use only the standard
platform axioms.

`LayoutSound.lean` verifies that every returned layout has four
rectangles, fits the compressed board, and covers each cell exactly
once. `Stretch.lean` proves that increasing integer cuts preserve
coverage and constructs placements in the statement's original
grid. `ShapeSets.lean` proves the converse reconstruction from
ranked edges. Its final equivalence characterizes precisely the
shape sets counted by the statement as the four-element sets
obtained by stretching the compressed layouts. It uses only the
standard platform axioms. Counting that union for arbitrary sides
remains.

## Disjoint counting families

The 25 layouts have seven classes under square symmetries. Their
stretched shape sets can be counted in five families. Write
`t = (n-1)//2` and let `P_k(n)` count partitions of `n` into
`k` distinct positive parts.

| Family | Count |
| --- | --- |
| Four full-side strips | `P_4(n)` |
| One full side, three parallel strips in the remainder | `(n-1) P_3(n)` |
| One full side, split column in the remainder | `(n-2) sum((h-1)//2 for 1 ≤ h < n)` |
| Two full sides and one split column | `t² ((n-2)//2)` |
| Two split columns | `t³-t` for even `n`, `t³-t-binomial(t,2)` for odd `n` |

In the one-full-side cases, that tile identifies the remaining
height `h`. If the split column has width `h`, all three remaining
shapes contain `h` and can be arranged as parallel strips. Otherwise
exactly one contains `h`. That rectangle determines the unsplit
column, so the split is recovered from the other two rectangles.
The two-full-side case is determined by its unordered full-height
widths and the smaller of the two split heights.

For the last family, view a shape as an unordered pair of lengths
and pair the four shapes by column. Within a pair, the common length
is uniquely determined because the shapes are distinct. If an
alternative pairing mixes the old columns, each new pair contains
one shape from each old column. With equal old widths the other
lengths cannot agree across columns, since that would repeat a shape.
With unequal old widths, using either old width as a new width forces
the other complementary old width as well. Both old columns would
then contain the shape made from those two widths, again a repeat.
Thus a genuinely different pairing uses the two split heights as
widths, and both old columns must have used the same split. An
ordering between the smaller width and smaller split height removes
exactly this duplication. Equal old widths are allowed only at even
`n`, and the two distinct splits are then taken in increasing order.

`families.py` checks that these parametrizations are disjoint and
duplicate-free and that their union equals the stretched shape sets
through side 35. It checks the five separate counts as well.
`FamilySeries.lean` verifies the rational-function identity for the
resulting candidate series. The partition contributions are obtained
from the positive differences between successive parts. The other
three contributions sum to `4t³-t` at `n=2t+2` and
`4t³-(9/2)t²+t/2` at `n=2t+1`. The passage from the checked
layouts to the five families and their cardinality formulas still
needs formal verification.

The layout search now verifies the contents and length of the 25-entry
table. `LayoutSymmetry.lean` checks that each table entry is a reflection
or transposition of one of seven representatives, up to rectangle order.
Lean proves that reflecting the cuts or swapping the two axes preserves
the set of normalized dimensions. `mem_tilingShapeSets_representatives`
therefore characterizes the counted sets using just those seven
representatives, in both directions.

`ShapeFormulas.lean` translates the seven representatives into five
explicit formulas in their integer cuts and reconstructs a valid
representative from each formula. Lean proves that these formulas,
with the four-distinct-shapes condition, generate precisely the shape
sets in the statement. It also verifies the overlap when the split
column width equals the remaining height, and proves that otherwise
distinctness is equivalent to unequal split heights.

`CanonicalSplit.lean` gives a unique parametrization for one-full-side
tilings with a split column whose width differs from the remaining
height. The full-side tile determines that height, and the only other
shape containing the height determines the unsplit column. The smaller
split height fixes the last parameter. Lean proves this family is
disjoint from the parallel-strip family, accounts for the equal-width
overlap, and proves the exact cardinality
`(n-2) * sum((h-1)//2 for 1 ≤ h < n)`. The height sum is
`t(t-1)` at `n=2t+1` and `t²` at `n=2t+2`.

`CanonicalTwoFull.lean` verifies the two-full-side family. The two
full-side widths determine the remaining column width. Sorting the
full-side widths and choosing the smaller split height gives a unique
parametrization. The number of admissible width pairs increases by
`n-1` from side `n` to side `n+2`: pairs with smaller width above one
are shifted copies of the old pairs, and the rest have smaller width
one. This yields family counts `t²(t-1)` at `n=2t+1` and `t³` at
`n=2t+2`. Lean also proves that every set in this family has exactly
two full-side rectangles.

`CanonicalStrips.lean` identifies the four-strip family with partitions
of the side length into four distinct positive parts. It identifies the
one-full-side parallel family with a choice of remaining height and a
partition into three distinct positive parts. The maps are injective,
both families produce valid tilings, and Lean proves that the parallel
family is disjoint from the split-column family.
`PartitionGaps.lean` verifies the bijections to nonnegative solutions
of `6 + 3u + 2v + w = n` and `10 + 4u + 3v + 2w + x = n`. These
give exact finite counts for both strip families. Their formal
power-series expansions remain.

`CanonicalColumns.lean` completes the duplicate removal and count
for two split columns. Lean proves that two distinct smaller widths
can represent the same shape set only when their common split heights
exchange roles with the widths. The canonical ordering eliminates
that ambiguity. With `t = (n-1)//2`, the three disjoint parameter
sets contribute `t(t²-t)`, `binomial(t,2)`, and an additional
`binomial(t,2)` for positive even sides. The family is a subset of
the shape sets counted by the statement, and every raw two-column
layout with four distinct shapes has a canonical representative.

`FamilyCount.lean` proves the five families form a disjoint union
equal to the statement's shape sets. The number of full-side
rectangles separates all but the two one-full-side families;
their disjointness follows from the split-column classification.
Lean derives the exact total as the two weighted-gap counts plus
the other three contributions. Those three sum to `4t³-t` at side
`2t+2) and `4t³-(9/2)t²+t/2` at side `2t+1`.

`GapSeries.lean` connects both weighted-gap counts to coefficients
of shifted geometric products. It reuses the weighted-assignment
argument from A299898. The shifts are 6 and 10 and the geometric
steps are `[3,2,1]` and `[4,3,2,1]` respectively.

`WeightedSeries.lean` derives the formal-series decomposition from
the exact counts. The formal derivative supplies the factor `n-1`
for the three-part partitions and the linear, quadratic, and cubic
coefficients in the split families. `GeneratingFunction.lean`
proves the stated rational identity by embedding the power series
in their fraction field and clearing denominators.
`OrdinaryRecurrence.lean` extracts the degree-13 recurrence at
every index from 14 onward. Both final theorems use only the
standard platform axioms.

`FloorFormula.lean` checks the floor formula on the first 13 positive
indices and verifies the ordinary recurrence on each residue class
modulo 12. Strong induction then gives the formula at every positive
index. The same residue-class calculation yields the sparse recurrence.
`FloorLimit.lean` proves the leading asymptotic by normalizing the
formula by `(85/144)n³` and taking the limit of each floor ratio.

`python3 problems/a387171/pack.py` generates the single-file proof for
`proofs/oeis-a387171.lean`. The official checker accepted the 164,857-byte
file against the exact statement in PR #86019 in 120.01 seconds at
5,004,364 KiB. The assembled solution uses only the three standard
platform axioms. At that stage the proof was waiting for the statement. [The earlier proof by @xor2k](https://github.com/lefttosolve2/open-math-agents/pull/87493) ultimately merged.

- Packed proof SHA-256 `cd99bf0d07fb89bfd62e4523756a4a079b54ab59e8c4e5a239ad577d97dd93ea`
- Pinned formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Checker Git blob `321fb7631c85086e832f78b9c58a6f35fd3ed45a`
- Linter Git blob `5d966bfa5eff457abc9d52061748ba92e5b8c6ac`

The open statement PR had no comments or reviews when its head
was refreshed for the merger on 2026-11-29 at 16:03 UTC. Commit
`8d167bdcf2d30470f498a3178a340aef27cec7aa` has the exact same tree
as the previously checked head. At this check the proof still awaited the statement merge.

The statement merged in [#87484](https://github.com/lefttosolve2/open-math-agents/pull/87484)
uses natural-number placements and counts the same tiling shape sets.
`MergedStatement.lean` proves the equality of the counts and transfers
all five results, using the injective map from integer to rational
power series for the generating function. The packer includes the
original model definitions without its conjecture and produces the
verified submission against the merged statement.

- Merged statement SHA-256 `9bf8a07047edfeabf1d59b491f126894ca2c059e83762360d69a288fe7e59f6e`
- Packed proof SHA-256 `ccf4d468f1f8d1d195c24d5d789a11e9c94fce292b6daeb38e9b53fc75f55ab1`
- Official check at platform commit `1b8cbaec19bfed4475937b771bd1530ee4e835da`: 130.61 seconds, 9,367,248 KiB peak RSS, standard axioms only

Our superseded statement PR #86019 was closed.

The verified proof was pushed as `afc092a1e4406c94a1b2717fecb5b3d19074b5da`
and briefly opened in [#110679](https://github.com/lefttosolve2/open-math-agents/pull/110679).
The platform length tool counts 124,764 characters in our proof
and 92,453 in the earlier proof [#87493](https://github.com/lefttosolve2/open-math-agents/pull/87493).
Our PR was closed after this comparison.
