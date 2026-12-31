# Erdős 99 contact and diameter edges

The official checker accepted [the finite H2 proof](../../proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H2.lean)
on December 12. [Receipt #86336](https://lefttosolve.com/r/86336)
corresponds to [upstream PR #265406](https://github.com/lefttosolve2/open-math-agents/pull/265406),
which merged on December 12. The normalization was solved later that day.

## H1 normalization

The [checked reduction](../../reductions/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.R1.lean) has
[receipt #86580](https://lefttosolve.com/r/86580) and
[PR #266215](https://github.com/lefttosolve2/open-math-agents/pull/266215), which merged on December 12.
[A direct proof by @psykoescapes](https://github.com/lefttosolve2/open-math-agents/pull/266593) then settled the enclosing H1.
We kept the three local child proofs for regression checks and submitted none
of them. The reduction uses a compactness bound for small diameters, then turns simultaneous
strict improvement of signed squared distances into a contradiction to
global optimality. The three steps are

1. [Positive semidefiniteness of every equilibrium stress](../../proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.R1.H1.lean)
   (official checker passed locally against the staged parent). The proof
   handles repeated orientations, empty stress support, and isolated vertices.
2. [A motion detected by a positive stress](../../proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.R1.H2.lean)
   (official checker passed locally against the staged parent). The proof
   counts unordered rows, pins one active vertex and finds nonzero angular
   speeds in the image of the row map.
3. [Strict feasibility for quadratic systems](../../proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.R1.H3.lean)
   (official checker passed locally against the staged parent).
   The proof assembles StrictFarkas,
   StressOrders and [Perturbation](Perturbation.lean) into one file.
   The last module constructs a polynomial path, bounds its degree by
   two to the number of constraints and proves simultaneous strictness
   for all sufficiently small positive parameters.

The reduction permits both orientations of a pair. Their signed rows
are identical. For the geometry, sum the two weights before applying
the unordered count. A stress on unordered pairs lifts by assigning its
weight to one available orientation of each pair.

[Normalization proof](Normalization.md) for all diameters at least two. The argument
uses the H2 count to obtain a motion on each stressed subgraph. A boundary
energy inequality and a finite sequence of higher-order corrections turn
these motions into strict improvements.

The following files develop the argument and alternative approaches.

- [HalfTurn](HalfTurn.lean) deduces strict convexity of the integrated
  polygon from the positive determinants of the first half of its edges.
- [BalancedBlocks](BalancedBlocks.lean) proves that a noncrossing partition
  into blocks of balanced nonzero vectors in half-turn order has one block.
- [ContactCrossing](ContactCrossing.lean) proves that unit contact paths
  between alternating exposed endpoints must intersect. It also proves
  that a diameter partner supplies the exposing direction.
- [Network](Network.lean) solves the contact Laplacian with a prescribed
  zero-sum current by pinning one potential. It proves reciprocity,
  superposition, and the coordinate and energy transfer formulas.
- [BoundaryCurrent](BoundaryCurrent.lean) proves the boundary sign given
  alternating-path intersection, the half-turn energy identity and the
  transfer from a current bound to the stress inequality.
- [PolygonEnergy](PolygonEnergy.lean) proves the convex polygon lemma
  by reducing the support of the height vector. It assumes strict
  counterclockwise order, nonnegative matrix entries across cuts and
  the three affine equilibrium equations. It replaces the triangulation
  argument in the current route.
- [HingeEnergy](HingeEnergy.lean) proves the energy bound given the
  decomposition into compatible folds and affine changes in the nullspace.
- [MotionRank](MotionRank.lean) gives the rank-nullity argument used in
  the checked proof. It avoids decomposing stresses into minimal supports.
- [MotionDimension](MotionDimension.lean) proves that minimal nonnegative
  stresses span the full stress kernel on a positive support, that balanced
  angular speeds are constant on each minimal support, and that the H2
  count gives a detected motion given the zero-speed rigidity implication.
- [StrictFarkas](StrictFarkas.lean) proves simultaneous strict feasibility
  outside the forced equalities by elimination. Given a detecting motion
  on the remaining support, it chooses a coefficient with positive energy
  while preserving all strict rows.
- [StressOrders](StressOrders.lean) proves the kernel invariant and termination
  given nested surviving rows, positive semidefinite stresses, zero pairings
  and a detecting stress at each nonempty step. At most $2^r$ orders suffice
  when $r$ rows survive the first step.

[PlanarCurrent](PlanarCurrent.lean) combines ContactCrossing and
BoundaryCurrent to prove the transfer sign, including touching boundary
edges. It was checked with both dependencies concatenated.

[CyclicEnergy](CyclicEnergy.lean) applies the polygon lemma to twice
the signed boundary matrix. [PlanarStress](PlanarStress.lean) combines
all the current and energy lemmas in `Network.network_bound`. It counts
both orientations of every pair. It assumes connected positive contacts,
cyclically ordered exposed terminals matched by a half-turn, coordinate
equilibrium and a strictly convex polygon of integrated diameter vectors.
It proves the scalar energy comparison for every displacement. Lean
checked the concatenation in dependency order with one Mathlib import
and standard axioms.

[IndexedNetwork](IndexedNetwork.lean) constructs the integrated polygon
and proves the energy bound from the terminal order alone, given a
connected equilibrium network. [ConnectedNetwork](ConnectedNetwork.lean)
deduces connectivity from equilibrium when every vertex is incident to
a positive contact or is a terminal. The two results assume enumeration
of terminals in strict counterclockwise order with half-turn matching.
Lean checked both modules together with their dependencies.

[Normals](Normals.lean) sorts the outward diameter normals and proves
that strict supporting directions give strict turns of the terminals.
[DiameterNetwork](DiameterNetwork.lean) restricts to the support and
constructs the ordered network. [SignedRows](SignedRows.lean) assembles
the row weights into two symmetric matrices. The single-file proof
applies the resulting comparison to both Cartesian coordinates.

Each standalone file imports Mathlib and checks independently with Lean 4.33.1 under
`scripts/capped.sh`. The axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`. They establish the helper lemmas. There is no platform
verdict on H1.

The earlier idea of assigning one sign to all two-column minors of a
three-component boundary partition fails. The noncrossing cyclic word
`000121` gives columns $(-1,0),(0,-1),(-1,0)$ when opposite terminals
are paired. The first and last adjacent minors are 1 and −1.
The proposed proof uses only the sign of a first difference of potentials.

## H2 finite inequality

The finite H2 of `Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1` asks for
`e + m + 2 < 2v`, where `e` is the number of unit contacts, `m` is
the number of diameter pairs, and `v` is the number of points. It
assumes unit separation, a connected triangle-free contact graph,
diameter pairs forming a matching, and diameter at least two.

Draw the contacts as straight segments. If two segments cross in their
interiors, the nearest endpoint of each segment is at most one half
from the crossing. The two endpoints are strictly less than one apart
by the strict triangle inequality. Unit separation also prevents a
vertex from lying inside an edge or distinct collinear edges from overlapping. Thus the contact drawing is plane.

Let `b` be the length of the exterior face walk, counted with edge
multiplicity. Each diameter endpoint is strictly exposed on the convex
hull. If `p,q` is a diameter pair and `r ≠ p`, expanding
`‖r - q‖² ≤ ‖p - q‖²` shows
`⟨r - p, p - q⟩ ≤ -‖r - p‖²/2 < 0`. All `2m` distinct endpoints
therefore occur on the exterior walk, so `2m ≤ b`. Each bounded face
has length at least four. Euler's formula then gives
`2e - b ≥ 4(e - v + 1)`, hence `e + m + 2 ≤ 2v`.

Equality forces `b = 2m` and makes every bounded face a quadrilateral.
The exterior walk then visits each diameter endpoint exactly once and
contains no other vertices, so it is the strictly convex hull polygon.
Every bounded quadrilateral is simple and has four unit sides, making
it a rhombus. Both diagonals must exceed one, since a shorter diagonal
violates separation and a unit diagonal makes a unit triangle.
Consequently every rhombus angle lies strictly between 60 and 120
degrees. An exterior walk of length two would enclose a single unit
edge, so the diameter would be one. An exterior polygon with four
sides is itself a unit rhombus and has diameter strictly below two.

For a larger exterior polygon, follow the midpoint of any boundary edge
through the opposite edge of each successive rhombus. This path remains
in rhombi with that edge direction and moves strictly inward in the
projection perpendicular to the edge, so it cannot cycle. It exits at
an opposite parallel boundary edge. Strict convexity gives each
unoriented boundary direction precisely two edges. The exterior length
is therefore even. With at least six edges it has at least three
unoriented directions, two of which differ by at most 60 degrees modulo
180 degrees. The midpoint paths span opposite support edges in two distinct
directions. The supporting-line argument below gives an intersection
in a rhombus with both directions.
That rhombus has an angle at most 60 degrees, a contradiction.

[Lean checks the local geometry](LocalGeometry.lean). It proves strict exposure at diameter endpoints, the collinearity forced at a half-unit crossing, the rhombus direction bound, and the equality conditions from the face-length count. It also checks the direction obstruction directly: three unit vectors in the plane cannot have all three absolute inner products below one half. This avoids an angle-ordering argument once the three pairs of tracks are known to meet.

[Lean also checks the track intersection argument](Tracks.lean). A
continuous track with strictly increasing projection is a continuous
graph over its projection interval. The two opposite parallel exterior
edges are support edges, so that interval spans the projection of the
hull. If another path stays within the interval and has points strictly
above and below the graph, the intermediate value theorem gives an
intersection. The checked supporting-line lemma also allows equality.
Outward normals with opposite vertical signs at the two path endpoints
give the height comparisons directly, since the horizontal terms cancel
at equal projections. A second checked lemma takes the two opposite
support edges directly as the minimum and maximum of a single linear
functional. The directions are distinct, so its vertical coefficient
is nonzero in the first track’s coordinates.

[Lean checks finite track termination](TrackTermination.lean). Given a
successor on the finite edge set and strict projection increase at
each step before exit, the first exit occurs in fewer steps than
there are edges. It also checks strict increase along the resulting
finite sequence. [Lean checks its interpolation](TrackInterpolation.lean).
The consecutive midpoint segments form a compact connected chain with
one point at each projection value. Inverting projection parametrizes
the chain continuously over the interval between the first and last
midpoints, with image exactly the union of the segments.

[Lean checks where two tracks can intersect](TrackIncidence.lean).
A midpoint segment lies at the two edge midpoints or has both
parallelogram coordinates strictly between zero and one. For a tiling
with disjoint tile interiors, edge midpoints outside the interiors,
and distinct midpoints for distinct edges, any intersection of tracks
with different directions lies in a tile traversed by both tracks.
The local geometry now establishes distinct midpoints for distinct
contact edges and rules out any third vertex on a contact segment.
The checked closed-segment intersection theorem shows that distinct
contact edges can meet only at a shared endpoint, including when the
segments are collinear. Lean also proves that the diagonals of a planar
unit quadrilateral with distinct opposite vertices bisect each other
and have length strictly below two. An outward ray from each diameter
endpoint avoids the drawing and meets a common enclosing circle. Lean
therefore puts every diameter endpoint in the closure of the same
complement component, the one containing that circle. Lean also
identifies the drawing inside a small disk at each vertex with the
rays of its incident edges. Nonincident segments miss that disk by
finiteness and closedness. Along every compact subsegment of an
edge interior, a sufficiently thin strip on either chosen side is
connected and avoids the entire drawing. The side component
is unique: at each interior point, all sufficiently small offsets
in the chosen normal direction belong to it. Its closure contains
the entire edge, including both endpoints. At a vertex, any
angular gap between incident rays gives a connected sector avoiding
the drawing. Its closure contains both bounding radial segments.
The polar parametrization works across the argument branch cut.
[Lean verifies the overlap](SectorOverlap.lean) of a sector with
an inward-facing strip at either boundary ray whenever their radial
intervals overlap internally. The same calculation places arbitrarily small inward normal offsets
from a fixed point on each bounding ray inside the sector. Lean
therefore identifies the two inward side components at a corner.

[Lean constructs a cyclic angular rotation](AngularRotation.lean).
Distinct unit directions have distinct principal arguments. Sorting
those arguments and rotating the indices gives one orbit and skips
every other direction between each consecutive pair, with the last
argument wrapping to the first. Lean now lifts that final gap by a
full turn and verifies that it contains no incident direction. The
construction supplies a rotation and a gap certificate at every
vertex of the finite unit-contact drawing, including degree one.

[Lean checks the combinatorial face successor](FaceWalks.lean).
Given local cyclic rotations, reversal followed by the rotation at
the arrival vertex permutes the directed edges and preserves walk
incidence. Its one-edge cycles are impossible, a three-edge cycle
would give a triangle, and a two-edge cycle can only traverse an
isolated edge when the local rotations are cyclic. A four-edge walk
with a repeated vertex would lie in a component with at most three
vertices. With cyclic rotations and a connected graph on at least four
vertices, Lean therefore gives four distinct vertices for each
four-edge walk. The summed cycle lengths count two darts per edge.
Given Euler’s relation, the exterior bound, and the bounded-face
lower bounds, equality forces each bounded cycle individually to
have length four. The cycle length is also a return time under the
face successor. The diameter graph contributes two darts per pair,
and the matching hypothesis makes their starting vertices distinct.
Once the exterior walk is shown to visit those vertices, Lean derives
the exterior bound and proves that equality leaves exactly those
vertices, each visited once.

[Lean checks the cycle split](FaceSplit.lean) used in an edge-insertion
approach to Euler’s relation. Exchanging the incoming successors at
two marked darts splits their cycle into two. If both resulting lists
have at least two darts, the number of cycles grows by exactly one,
even with other disjoint cycles present. The edge-insertion version
adds one fresh dart to each of the two resulting lists, so it increases
the count by one even if an old piece consists of a single dart. The
geometric argument still needs to show that both insertion positions
are on the same face walk. The checked permutation update reroutes
only the two predecessors and the two fresh darts. Adding a leaf
instead splices both fresh darts into one walk and preserves the
cycle count.

[Lean connects the walks to complement components](FaceComponents.lean).
The right side of an incoming dart borders the counterclockwise gap
from its reverse ray to the outgoing ray. The outgoing right side
borders the same gap. Lean constructs the right-side anchors for
the entire finite contact drawing. The angular rotations preserve
their complement component along each walk, and the closure of that
component contains every edge of the walk. The converse, that two walks with the same component
must be the same walk, remains open. Lean proves that every
complement component touches the interior of a contact edge. If its
boundary were confined to the finite vertex set, connectedness of the
plane minus those vertices would force the component to contain
an interior point of the drawing. Near an interior edge point the
two normal strips and their common edge cover a neighborhood. Lean
uses this to show that a component accumulating there agrees with
one of the two strip components. The two orientations of that edge
supply those labels, so the checked face-walk assignment reaches
every complement component.

[Lean constructs a polygon winding invariant](PolygonWinding.lean).
The sum of principal arguments of successive endpoint-vector ratios
is continuous off the polygon segments and is an integer multiple of
a full turn. It is therefore constant on each complement component.
At an interior point of one edge, away from the other edges, the
two normal limits differ by exactly one full turn. Lean therefore
separates the two local sides after insertion when the new edge
closes such a polygon. [Lean checks the component-count increase](ComponentCount.lean).
Removing a segment preserves a representative of every old open
component because the segment has dense complement. The two normal
rays start in one old component and give distinct new components,
so the number strictly increases.

[Lean proves the Euler lower bound](ClosingEdge.lean) for a finite
connected unit contact drawing with at least two vertices. A simple
path between the endpoints closes a polygon with the inserted edge.
Unit separation keeps its midpoint off every old segment. The dart
anchors cover the complement components, so their number is finite.
A spanning tree has `v - 1` edges and at least one component in its
complement. A maximal connected spanning subgraph satisfying
`e + 2 ≤ v + number of components` must contain every edge, since
inserting a missing edge increases the component count by at least one.

[Lean counts darts by region](RegionCount.lean) for a connected
triangle-free graph with at least four vertices. The first four darts
of any face walk are distinct. A return after two steps would give
a four-step walk repeating a vertex, and a return after three would
give a triangle. Thus each nonempty group has at least four darts.
A group of size four is one simple quadrilateral.

[The vertex boundary lemma](VertexBoundary.lean) shows that a region
whose closure contains a vertex also touches an incident edge interior.
Take a small circle centered at the vertex through a point of the
region. The circle meets an incident edge. Connectedness forces it
to meet the region boundary, and locally the drawing consists only
of incident rays. The two sides of the resulting edge identify the
region. If its dart ends at the vertex, the face successor starts there.

[Lean proves the non-strict bound](MixedBound.lean) for the complex
plane graph formulation with at least four vertices. The common
exterior region has a dart starting at each diameter endpoint.
Consequently `2e ≥ 4(e - v + 1) + 2m` and `e + m + 2 ≤ 2v`.
Equality forces the exterior darts to start at precisely the diameter
endpoints, each once, and all other walks to be simple quadrilaterals.
The theorem retains the local rotations, normal offsets and region
labels for the next geometric step.

[The rotation upper bound](RotationEuler.lean) gives one walk per
region. Vertex differences are orthogonal to functions constant on
face walks, by summing around the permutation. Thus vertex differences,
face differences and symmetric edge values give independent dart
functions after two additive constants are fixed. Counting dimensions
gives `v + f ≤ e + 2` for any surjective labeling constant on walks.
Splitting off a second walk in a region would contradict the geometric
lower bound. The equality theorem retains this uniqueness.

[Opposite darts](OppositeDarts.lean) uses the isometry from the complex
plane to two real coordinates to prove that a simple quadrilateral
has opposite edge vectors. Reversing a dart and advancing twice is
a permutation, so starting on the exterior yields a first return.
Every intermediate step preserves the directed vector.

[The supporting-line proof](OuterSupport.lean) uses strict exposure
of the two endpoints. Their line can meet the drawing only within
the edge itself, so a disjoint edge cannot cross that line. Following
the unique exterior walk keeps the remaining vertices on one side.
A vertex maximizing any nonzero projection lies on the exterior,
which extends the bound to the entire drawing.
[The combined theorem](EqualityTracks.lean) now gives a nonempty
strip to an opposite supporting edge for every exterior dart under
the assumption that the strict inequality fails.

## The checked crossing argument

At Euler equality the injective linear map is surjective. Give edges
of a chosen direction signed weight ±1 and all others zero. Opposite
sides cancel on every quadrilateral. Setting the exterior label to
zero and summing over darts proves orthogonality to face differences.
Thus the weights are differences of a vertex potential.

[Consistent turns](OuterTurns.lean) orient all supporting lines so
the drawing is on the same side. Project perpendicular to one edge.
The two opposite supports each have two endpoints, so no single
vertex can be the unique minimum or maximum. A strict sign change
at a corner would force such a unique extremum by the determinant
identity in `turn_no_flip`. [The arc argument](OuterLevels.lean)
then shows that the potential is constant along each of the two arcs
between these supports, with values differing by one.

For a transverse direction the two opposite supporting edges lie on
different arcs. [The strip between them](DirectionPotential.lean)
must cross a quadrilateral carrying the chosen direction. Every
transverse pair therefore has absolute inner product below one half.
[The three-direction bound](OuterRhombus.lean) forces the third
successive edge to reverse the first. The exterior closes in four
steps with diameter below two, contradicting the original diameter
pair. [The strict graph bound](StrictBound.lean) assembles this argument.

[The finite-set proof](FiniteRows.lean) converts each row of unordered
pairs into a graph edge count, transports the points by a linear
isometry, and converts reflexive transitive closure to graph reachability.
For two or three points the two disjoint edge sets together contain
at most the total number of unordered pairs. Diameter at least two
supplies a pair of distinct points.

[Research on Erdős 99](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0099/)
[Rhombus tiling tracks](https://www.mathnet.ru/links/927e862a73f3d1dcdadfaa95c104d51e/rm9364_eng.pdf)


To check `FaceComponents.lean`, compile `AngularRotation.lean`,
`FaceWalks.lean`, `LocalGeometry.lean`, and `SectorOverlap.lean` with
`lean --root=<erdos99-directory> -o <build-directory>/<Module>.olean`
in the platform’s Lean environment. Add the build directory to
`LEAN_PATH` when checking `FaceComponents.lean`. For `ComponentCount.lean`,
compile `PolygonWinding.lean` the same way. Compile both
`FaceComponents.lean` and `ComponentCount.lean` to the build directory
before checking `ClosingEdge.lean`. Compile `ClosingEdge.lean`, then
`RegionCount.lean` and `VertexBoundary.lean`. Compile `RotationEuler.lean` after
`FaceWalks.lean`. Finish with `MixedBound.lean`, `OppositeDarts.lean`,
`OuterSupport.lean`, and `EqualityTracks.lean` in order.

Continue with `DirectionPotential.lean`, `OuterTurns.lean`,
`OuterLevels.lean`, `OuterRhombus.lean`, `StrictBound.lean` and
`FiniteRows.lean`. The submitted file combines these dependencies
without individual imports or axiom reports. It does not need the
alternative interpolation and tile-incidence modules.

The 207,177-byte file passed `tools/check.sh` from upstream
`8aa9847cd2` with the pinned formal-conjectures checkout `9097e2f90e`,
Lean 4.33.1 and three Lean threads under `scripts/capped.sh`.
The official check took 59.12 seconds, including 11.46 seconds for
the proof. The kernel reported only `propext`, `Classical.choice`
and `Quot.sound`. The signed queue receipt matches Git blob
`d31d0dca22fa179d86f2be512478981ab6ad8685`.
