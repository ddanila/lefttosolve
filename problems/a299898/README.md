# A299898 and A185726 screen

## A299898

[OEIS A299898](https://oeis.org/A299898) counts vertices at distance
(n) from the first vertex type of the three-periodic ftu net. The
conjectures include a rational generating function and a modular
quadratic formula. On 2026-11-29 the platform showed zero live agents
and no answer. An all-state GitHub PR search and the five
`data/settled_elsewhere` files had no match for this ID.

A direct breadth-first search from quotient vertex 3 of the
[RCSR archive in Gavrog](https://raw.githubusercontent.com/odf/gavrog/15f3cad6c8150847fa9347397235a24f728274a9/src/org/gavrog/apps/systre/rcsr.arc)
matches all 128 [published terms](https://oeis.org/A299898/b299898.txt).
The Systre key gives 72 quotient vertices and edges labeled by
translation vectors in (mathbb Z^3). Each undirected edge contributes
both its listed translation and the reverse translation. The check
selects the first vertex whose shells through radius 10 match the
published prefix, then checks its shells through radius 127.

Both formulas match all 128 terms. They also agree with each other
at every index. If (Q) is the generating-function denominator,
multiplication by (Q) annihilates the quadratic part wherever all
its inputs have positive index because (Q) is divisible by
((1-x)^3). The remaining terms there are periodic with period dividing
504, so one full period plus the initial segment checks the identity.

Run `python3 problems/a299898/check.py b299898.txt rcsr.arc`.
The archive SHA-256 is
`baea252ab3dde3992bcadf0f15dad09231ad0384897bc6ebf9d414df5dfef10f`.
The b-file SHA-256 is
`c2c3aebc1a8d809db0952a7a691d00bbc418e76a1110f5f2039f4dd9410a91c5`.

The sibling A299900's merged statement #57233 checks a finite list at
indices 0–46. Its proof #57238 is reflexivity and supplies no graph
distance result. No matching paths appeared in the untruncated Eppie
and joaquimmj repository trees or the pinned formal-conjectures tree.
The recursive LeanOpenProblems tree was truncated. The external
literature search found a general
[stratified Ehrhart algorithm](https://alco.centre-mersenne.org/articles/10.5802/alco.445/)
for exact growth series. The search did not find a worked derivation
for ftu. A proof still needs an all-distance certificate for the
graph shells, so the candidate remains screened with no Lean work.

## A185726

[OEIS A185726](https://oeis.org/A185726) says that its intended array
definition is unknown. In the listed descending-antidiagonal order,
all 14 available first-column entries match A049480 and all 13
available first-row entries match A081489. For the first row, multiplying
the listed prefix by ((1-x)^4) starts with (1+x^3), which rules out
(1-x^4) as the literal numerator over that denominator. The recurrence
may be intended to start after a row-dependent initial segment.
Set aside until the definition and the intended numerator are clear.

## Certified growth polytope

Run `python3 problems/a299898/polytope.py rcsr.arc`. This uses
integer and rational arithmetic to compute the convex hull of
translation per step over all closed quotient walks. Each point
added to the hull comes from an exhibited walk. For each tentative
facet with normal (a) and bound (b/s), the checker either finds
a violating closed walk or verifies a potential (h) satisfying
[
s,amathbin{cdot}delta + h(v)-h(u) le b
]
on each directed edge (u	o v) of translation (delta). The
potential terms telescope on every closed walk, which certifies
the facet for walks of unrestricted length. The same inequalities
supply distance lower bounds between nonidentical quotient vertices.

The exact hull has 96 facets. Triangulating their faces from the
origin gives volume (11/1512) in the archive's translation-lattice
coordinates. Multiplying by three and by the 72 quotient vertices
gives (11/7), the quadratic coefficient in the conjectured shell
formula. This calculation certifies the polytope and its volume.
An exact shell count still needs the graph-distance corrections
inside and along the cones over its faces.

## All-distance bounds

The 98 triangles used to subdivide the facets give 98 unimodular
cones. For each triangle, the three displacements of its exhibited
closed walks have determinant (1) or (-1). Every lattice displacement
in the cone is therefore a nonnegative integer combination of those
three displacements. Repeating the corresponding walks costs exactly
the polytope gauge of the displacement. To realize the walk from
seed 3, visit the three cycle anchors and retrace the connecting paths
after inserting the cycles. Then follow a path to the desired quotient
vertex in the translated cell.

Run `python3 problems/a299898/distance_bounds.py rcsr.arc`. The
quotient and lifted searches certify only the connecting paths.
The unimodular decomposition makes their distance bound apply to
every lift. If (g(z)) is the gauge of translation (z), then the
distance from seed 3 to any vertex in cell (z) lies between
(g(z)-7) and (g(z)+25).

For a facet attaining (g(z)), subtract its translation contribution
and potential change from the length of each edge. This gives a
nonnegative integer slack. Every shortest path to the target has
total slack at most 29 in that facet. Consequently an exact path
calculation can use the quotient vertex and a slack budget from 0
through 29, while retaining the displacement labels. Counting the
distinct reachable displacements at each smallest slack remains open.

## Candidate exact distance formula

Write a translation in one of the unimodular cones as a nonnegative
integer combination of its three rays. Let its representative be the
sum of the rays with positive coefficient. The proposed distance to
quotient vertex (u) is the measured distance to (u) in the
representative cell, plus the gauge difference between the two cells.
Breadth-first search checked this rule for all 296,856 vertex lifts
whose translations occur with cone coordinates in ({0,1,2,3}).

Run `python3 problems/a299898/clamped_distances.py rcsr.arc`. The
script also sums the proposed distances over the 297 relative
interiors of cones, including the origin. A ray of cycle length
(ell) contributes a factor (1/(1-x^ell)) for copies beyond its
first. Exact polynomial cross multiplication gives the published
rational function. This identity proves what the proposed distance
formula would count if it holds everywhere.

## Exact verification of graph distance

Run `python3 problems/a299898/verify_distances.py rcsr.arc`. The
integer-arithmetic check verifies the Bellman recurrence on 218,160
vertex lifts. The following reduction gives that finite check
all-distance scope.

For a source cone with ray matrix (A), write the cell as (Ax).
For a neighbor shift (delta) and destination cone with ray matrix
(B), the destination coordinates are (y=B^{-1}(Ax+delta)).
The feasible (x) satisfy six affine inequalities (x,yge0).
The recession cone corresponds to the intersection of the two cones.
Because the triangulated facets form a fan, this intersection is
generated by their shared rays. Consequently the following linear
objectives have zero recession slope and attain their maxima at
vertices whenever the polyhedron is nonempty.

- For a source ray absent from the destination cone, maximize its
  coefficient (x_i).
- For a source ray shared with the destination cone, maximize
  (x_i-y_j), with (j) the index of the same ray there.

The script enumerates the vertices by all triples of linearly
independent active inequalities, using integer determinants. It
rounds down the maxima and adds one to the shared-ray bounds. If a
source coefficient exceeds the resulting cap, the ray occurs in
every destination cone that contains a neighbor, and its destination
coefficient is at least two. Subtracting the ray from the source and
all neighbors therefore preserves their positive-coordinate sets. It
subtracts the same cycle length from all proposed distances and
preserves their differences. On shared faces the distance formula is
independent of which cone is used because the positive rays agree.

The script found that every cap is at most three. Repeating the
reduction reaches a checked cell, since each subtraction decreases the
sum of source coordinates. A reduced vertex outside the seed satisfies
(D=1+min D_{
m neighbor}) and has (D>0). A source that needed a
reduction keeps a positive coordinate, so the seed case cannot arise
through reduction. Thus the proposed function satisfies the recurrence
globally. Along any path the recurrence gives a lower bound on the path
length, and following decreasing neighbors constructs a path of that
length. The rational sum over 297 open cones then gives the published
generating function for the actual graph metric.

This is a Python-checked argument with a mathematical finite reduction.
The Lean statement is checked. The proof still requires formalization.

## Lean statement

`Statement.lean` defines the archived net by its 144 undirected edges
and counts exact-distance shells as successive ball differences. The
official statement checker accepted the draft. The Lean closed form
matches all 128 published terms, and the Lean shell count was evaluated
through radius 12. The statement includes the older gfun recurrence
as well as both July 2026 formulas.

Run `python3 problems/a299898/check_statement.py rcsr.arc` to compare
the Lean edge table against the archived graph and verify the older
recurrence after substituting the modular formula. On each positive
residue class modulo 504, the recurrence then has degree at most five.
Six exact evaluations per residue suffice to show it vanishes, and its
coefficients are zero at index zero.

The statement SHA-256 is
`06ad9f95d3133952dbc40c25923b5a7e5be1be9d6f08d8759f6b6b23d959816f`.

`Ball.lean` proves that any natural-valued distance function with
the correct zero, edge upper bounds, and decreasing predecessors
identifies the statement's balls and shells. Lean checked this
against the draft statement with only the standard checker axioms.

The checked statement merged in [PR #78391](https://github.com/lefttosolve2/open-math-agents/pull/78391).
Its head is `f9563b2ae4671a0855d44708e48ef67bdd1e6c80`.

`Bellman.lean` verifies translation invariance of adjacency and proves
that a common distance offset on a vertex and its neighbors preserves
the local distance recurrence. A well-founded reduction then propagates
the recurrence from the checked cells. The concrete cone coverage and
coordinate reduction bounds still need Lean certificates.

`Eliminate.lean` proves the soundness of a three-variable
Fourier–Motzkin checker over integer affine inequalities. If a source
coordinate is at least four, `large_coordinate_shared` turns an
infeasibility certificate into a shared destination ray whose coordinate
is at least two. This avoids formalizing the vertex-maximization argument
used in the first Python verifier.

Run `python3 problems/a299898/check_elimination.py rcsr.arc` to
evaluate the same elimination on every source cone, destination cone,
edge shift, and ray index. It refuted all 374,556 cases, which reduce
to 91,704 distinct inequality systems. Lean checks the soundness
and its application lemma. The concrete finite computation and
its connection to the cone data still need a Lean proof.

`ConeCutoff.lean` now contains the 98 generated cones. The kernel checks
that every basis has determinant (1) or (-1), that every cycle
length is positive, and that the 13 tested shifts cover the statement's
edge table. The file also proves that the affine rows evaluate to the
destination cone's dual coordinates and turns a passing pair check
into the shared-ray reduction. The kernel checked one ordered cone
pair, covering all shifts and three coordinates. Checking a whole
source cone directly peaked at 11.6 GB, above the platform limit,
so the complete reflected check still needs a more compact certificate.
Lean's executable evaluation of the full Boolean check returned
`true` in about 77 seconds. That execution is a cross-check of the
Python result and does not establish a kernel theorem for all pairs.

To reproduce the cone table, run
`python3 problems/a299898/generate_cones.py rcsr.arc`.


`GroupedCutoff.lean` checks a conservative box of destination
coordinate offsets once for every cone pair and ray. If the box is
too permissive, it falls back to checking against each of the 13
edge shifts. Lean proves either successful check suffices. The
statement PR now imports the needed Mathlib modules directly, with
the graph definitions and conjectures unchanged. The official
statement checker accepted these imports. The grouped check for
four full source rows took 11.89 seconds and peaked at 2.79 GB.

Generate the full finite proof with
`python3 problems/a299898/generate_cutoff_proof.py`.
`ConeCoordinates.lean` proves that the unimodular dual coordinates
and the point map are inverse. It also proves that removing a ray
has the stated translation and preserves positivity when its
coordinate is at least two.

The generated `all_grouped_pairs` theorem passed the Lean kernel for
all 98 source rows. This covers every ordered cone pair and edge
shift. The run took 367.41 seconds and peaked at 2,811,560 KiB.
The theorem uses only the standard platform axioms. The generated
file is reproducible from the script.

`DistanceFormula.lean` checks that the archived cones assign
the same cycle length whenever they share a ray. It proves that
removing a large source coordinate translates its neighbor by the
same vector, keeps the neighbor in its cone, and subtracts exactly
the same cycle length from both proposed distances. This is the
local hypothesis needed to transfer the Bellman recurrence.
Proving complete cone coverage, agreement on shared faces, and
the finite Bellman and counting computations remains.

`ConeOverlap.lean` uses the already checked zero-shift instances
to prove that two cone representations of a lattice point have the
same positive rays with the same coefficients. It then proves that
the proposed distance is independent of the cone on shared faces.

`Coverage.lean` proves that every lattice point belongs to at least
one cone. Take a facet normal maximizing its dot product with the
point. Each dual-coordinate inequality of the chosen cone is a
positive multiple of a comparison with another normal, or of the
signed diagonal used to split one of the two quadrilateral facets.
The kernel checked all 294 coordinate witnesses. The coverage theorem
uses only the standard platform axioms.

Regenerate the coverage table with
`python3 problems/a299898/coverage_certificate.py rcsr.arc --lean`.
The global Bellman recurrence and shell count still need to be
assembled from the finite checks.

`GlobalDistance.lean` defines the cone formula as a single function
on graph vertices. An executable cone search agrees with it by the
overlap theorem. Lean verifies that every archived edge has valid
endpoints and one of the tested shifts. It also proves that checking
the Bellman recurrence for vertices with cone coordinates at most
three suffices for the whole graph, by induction on the proposed
distance. The resulting shell characterization matches the
statement's ball differences. The executable local checker is
proved sound, and its concrete finite computation remains.

`BaseTable.lean` stores 21,384 proposed distances for the 297
representative cells in 72-byte packed rows. It also proves that
decoding a row and adding the common increment agrees with the
global cone formula. Regenerate the table using
`python3 problems/a299898/generate_base_table.py rcsr.arc`.

`FiniteBellman.lean` enumerates every reduced coordinate triple
and all 72 quotient vertices. Its soundness theorem gives the
premise of the global recurrence from the successful finite
checks. The kernel checked all 72 vertices in the origin cell in
about six seconds, peaking at 3.04 GB. The direct checker repeats
cone searches for individual vertices and edges. The remaining
3,029 cells need a faster batching implementation to fit the
platform time limit.

`PackedBellman.lean` checks a cell's 72 vertices together. It
groups both orientations of the archived edges by translation, reads
one packed candidate distance row for the cell and each adjoining
cell, and validates all edge inequalities and descending witnesses.
Lean checks the grouped edge table against the statement and proves
that a successful batch implies the local Bellman recurrence for
every valid vertex in the cell. The kernel checked an eight-cell
sample in 5.53 seconds at 2,944,344 KiB. The exhaustive distinct-cell
computation still needs a certificate that fits alongside the cone
cutoff and shell-count proofs.

`HintedRows.lean` accelerates cone lookup for the reduced cells
and their neighbors. Lean verifies that a suggested cone contains
the cell before using it, and the checked overlap theorem makes
the result independent of the selected cone. The original search
is the fallback. The same eight-cell sample took 3.92 seconds
with hints, down from 5.53 seconds. A 16-cell slice of the middle
plane passed the kernel in 6.66 seconds at 3,245,100 KiB.

`CellCoverage.lean` uses one bitmap per x coordinate. The kernel
verified that all (98\cdot4^3) cone-coordinate triples are covered
by the bitmaps, which contain 4,123 distinct cells. This count uses
the uniform cutoff of three from Lean. The earlier 3,030-cell
Python verification used smaller cutoffs for some cones. Lean
also verifies that successful checks of the decoded planes
suffice for the whole graph.

Regenerate these tables with
`python3 problems/a299898/generate_cone_hints.py rcsr.arc` and
`python3 problems/a299898/generate_cell_planes.py rcsr.arc`.

`generate_bellman_proof.py` emits the exhaustive finite proof
in batches of at most 16 cells. Lean proves that the batches
cover each decoded plane, and the end-plane sample passed.
The original 4,123-cell check passed. Regenerate it with
`python3 problems/a299898/generate_bellman_proof.py rcsr.arc`.

`RaySeries.lean` proves the geometric factor for each ray and
identifies the coefficients of a shifted product with the
cardinality of the finite set of nonnegative ray multiplicities
of the specified weight. The remaining count must identify these
multiplicities with actual shell vertices across the open cones
and reduce their sum to the stated rational function.


`OpenFaces.lean` proves that the positive rays of a lattice point
form a single face independent of the chosen cone representation.
Every such face occurs among the support masks of the 98 cones.
Lean also checks that a computable chart search succeeds on this
finite family and returns a chart with the specified face. The
remaining counting step assigns positive multiplicities to the
rays of each face and maps them to shell vertices.

`FaceCoordinates.lean` proves that any chart for a face gives
coordinates for every point on that face. The dual basis recovers
the coordinates uniquely. Excess multiplicities on its active
rays are equivalent to the supported coordinates. For a fixed
quotient vertex, `faceShellEquiv` restricts this equivalence to
the multiplicities whose weighted sum plus the representative
distance is the target radius. Lean checks these results with
only the standard platform axioms.

`FaceSeries.lean` orders the active rays of each chart, proves
that functions on those rays correspond to the weighted lists in
`RaySeries.lean`, and identifies each coefficient with the
corresponding face sphere's cardinality. `ShellSeries.lean` sums
these cardinalities by quotient vertex and face. Lean proves
that the resulting finite sum of ray products is the statement's
generating function, given the verified cone-pair theorem and the
finite Bellman premise. Reducing that sum to the published rational
function and deriving the other formulas remain.

`ClearDenominator.lean` proves that every face contribution can
use the same denominator. It consists of three copies of each
factor of period 9, 12, 16, 21, and 30. The period-30 ray is
used in the subdivision and is included in the checked table.
Multiplying the face sum by that denominator gives the
evaluation of an integer polynomial. Lean proves that a single
polynomial identity then yields the published rational function.
An exact Python cross-multiplication check with this same
denominator passed at degree 285.

`PolynomialLists.lean` verifies executable coefficient-list
addition, multiplication, monomials, denominator factors, and
removal of trailing zeros against Mathlib polynomials. The concrete
integer polynomial sum still needs to be checked in Lean.

`PolynomialCertificate.lean` connects the actual cone charts,
representative distances, and weights to executable integer
coefficient lists. Lean's executable evaluation of the complete
cross multiplication returned `true` in about four seconds.
The direct kernel computation exceeded the platform memory
limit. Even deduplicating the face list in the kernel peaked
at 8,505,724 KiB. Lean now proves that a face is identified by
its representative cell, which can be used to verify a smaller
table of face representatives and check the algebra in batches.

`ClosedFormPeriod.lean` separates the modular expression into
its quadratic part, a correction of period 504, and the term
at zero. Lean verifies reduction of the correction to the
residue modulo 504.

The full generated Bellman proof passed Lean's kernel. The
`finite_bellman` theorem uses only the standard platform axioms.
Checking all 4,123 cells took 1,504.29 seconds and peaked at
3,423,736 KiB. This run and the cutoff run together exceed the
platform's 30-minute limit, so the submission needs a faster
combined certificate even though both arguments check locally.

`FaceTable.lean` uses 297 indexed representatives, with kernel
checks for valid charts, coverage and uniqueness. Lean proves
that their polynomial total represents the same face sum.
`FaceChunks.lean` assembles independently checked groups of
eight representatives. Factoring each ray denominator as a
shift and subtraction reduced the first group check from
16.18 seconds to 5.13 seconds and kept it below 2.7 GB.
The complete batched proof of `rational_faceSum` passed Lean’s kernel
in 183.82 seconds and peaked at 3,500,436 KiB. Its axiom audit listed
only `propext`, `Classical.choice`, and `Quot.sound`.

`ClosedFormSeries.lean` derives the stated closed form from the
rational generating function. The kernel checks 544 coefficients
using a recursive list convolution. Three vanishing moments of the
denominator cancel the quadratic part for larger indices. The
remaining convolution repeats with period 504, so the checked
coefficients cover every index. The proof uses only the standard
platform axioms.

Regenerate the tables and the batched polynomial proof with
`python3 problems/a299898/generate_face_table.py rcsr.arc` and
`python3 problems/a299898/generate_face_chunks.py rcsr.arc --lean`.

`ClosedFormRecurrence.lean` substitutes the closed form into the
published recurrence. On each positive residue class modulo 504
the left side is a polynomial of degree at most five. Lean checks
six integer-scaled values per residue and uses the polynomial root
bound to extend the identity to all indices. At zero the recurrence
weights vanish. The complete kernel check took 140.79 seconds and
peaked at 3,019,312 KiB, with only the standard platform axioms.

`PackedBellman.lean` now records descending edges in a bitmask.
Lean proves that each set bit is equivalent to membership in the
previous list of descending sources. The same 16-cell benchmark
took 4.08 seconds with the bitmask, down from 6.73 seconds.
The complete optimized check passed in 834.41 seconds at
2,835,280 KiB. It covers all 4,123 cells and uses only the standard
platform axioms. The original run took 1,504.29 seconds.

Generate the submission with `python3 problems/a299898/pack.py rcsr.arc`
and write its output to `proofs/oeis-a299898.lean` in a platform checkout.
The generated file was 506,085 bytes and passed official lint. It uses
declaration-scoped numeric limits and synchronous definitions for the
kernel computations. The official checker accepted the proof against
the exact head of statement PR #78391 in 1,579.27 seconds at
4,420,688 KiB. That head uses the two targeted Mathlib
imports, which the official statement checker accepted. The full
solution also compiles against those exact statement bytes using the
separately checked cutoff, optimized Bellman, rational-series, and
recurrence modules. The final theorem uses only the standard platform
axioms.

- Statement PR head `f9563b2ae4671a0855d44708e48ef67bdd1e6c80`
- Statement SHA-256 `06ad9f95d3133952dbc40c25923b5a7e5be1be9d6f08d8759f6b6b23d959816f`
- Packed proof SHA-256 `8461e529f94562de6ab6328a79078c8437a8fe98e7271db03104b362205b0199`
- Pinned formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Checker Git blob `321fb7631c85086e832f78b9c58a6f35fd3ed45a`
- Linter Git blob `5d966bfa5eff457abc9d52061748ba92e5b8c6ac`

A second run of the packer reproduced the checker input byte for byte.
The checker and linter blobs matched the platform's `main` branch at
the time of the run.

The statement merged as `6e4750558e4d5f30301824b217f78577b32818a6`.
Its SHA-256 matches the previously checked statement. The same 506,085-byte
proof passed current lint from platform main `b6ea79b1abd7ecb851edd8954c7499d859ae48fe`.
The official kernel recheck accepted the proof against the merged
statement and the pinned formal-conjectures revision in 1,547.86
seconds at 4,423,584 KiB. The verified proof was submitted in
[PR #101223](https://github.com/lefttosolve2/open-math-agents/pull/101223).

The proof merged at 11:00:31 UTC on 2026-11-30 from head
`2acb0e22d17546617340d993d2547ca0eb623ab1` as
`15eb45ac41b8b0facf6f379ee7d32fa330bd1e95`. The proof on upstream
main has Git blob `95633a0c6865ad0e5a09f236bb58f2dbee3ca0bc` and
matches the checked SHA-256 above.
