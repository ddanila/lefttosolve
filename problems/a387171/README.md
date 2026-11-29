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
