# MO 393635

The statement blob is `e3a65afb7b6b6f392618a4d10cfeae604050f7f6`. At upstream
`bee32f8a42`, the proof path was absent. The all-state title search found only
merged statement #175299, there was no pending exact-path receipt or desk note,
and none of the five settlement registries matched. The source comments discuss
spectra of real continuous-function rings and finite spectra of valuation rings.
[Original question](https://mathoverflow.net/questions/393635/a-kind-of-algebraic-sphere)

Use the affine algebraic simplices over the integers for the cosimplicial
scheme. The target for dimension n is the scheme-theoretic boundary of the
algebraic (n+1)-simplex. Its ring has relations Σ xᵢ = 1 and Π xᵢ = 0.
The source simplex ring is an integral domain, so every map to the boundary
lands in a facet. The subcomplex for each facet consists of tuples with the
corresponding coordinate identically zero. Intersections indexed by proper
sets of facets are the algebraic singular complexes of smaller affine
simplices. They contract by polynomial interpolation with any retained
vertex. The full intersection is empty. The subcomplex nerve lemma therefore
identifies the realization up to homotopy with the boundary of the simplex on
the n+2 facets.

There is also a concrete simplicial intermediate model. At each vertex of a
polynomial simplex, choose the least index with nonzero evaluated coordinate.
The resulting tuple of indices omits any coordinate that was identically zero.
This selection is natural under precomposition by every simplex operator.
Send an index tuple to the affine polynomial simplex with the given vertices.
Selection then recovers the original tuple. To compare the composite with the
original polynomial simplex, use the affine interpolation parameter
`u = Σ_{ε(j)=1} tⱼ` for a simplex `ε` of the interval. Both polynomials vanish
in every coordinate that was identically zero originally. Exact rational
tests checked 14,526 naturality, sum-one and omitted-coordinate instances for
a quadratic tuple under monotone maps between simplexes of up to five vertices.

Pinned Mathlib supplies `SSet.toTop`, its left Kan extension description,
realization of standard simplices, and the simplicial boundary construction.
The search found no ready nerve lemma for realizations of covers by
subcomplexes. The direct alternative requires the prism comparison for
realizing a simplicial homotopy and the realization of the boundary of the
simplex. This is the main formalization risk.

[Simplex.lean](Simplex.lean) checks with the cached Lean 4.33.1 and Mathlib
under the 7 GiB cap. It defines the cosimplicial affine scheme and proves
the sum-one relation, the coordinate pullback formula, identity and
composition, and the zero-coordinate criterion for the boundary product.
The same module constructs the boundary quotient and uses full faithfulness
of spectrum to identify maps into it with polynomial tuples that sum to one
and omit a coordinate. The equivalence is natural under precomposition by
simplex operators, giving a checked isomorphism of simplicial sets. The module also checks the vertex-selection map to the simplicial set of
index tuples. It evaluates along the map from the zero-simplex, which makes
its compatibility with all operators follow from composition of pullbacks.
The affine section is natural, selection recovers the labels, and the
polynomial interpolation to the affine representative preserves a zero
coordinate, commutes with pullbacks, and has the claimed endpoints. The interpolation now gives a checked Mathlib simplicial homotopy.

For the geometric realization comparison, a prism over an ordered simplex
can be subdivided by splitting its consecutive barycentric weights at the
interval parameter. The resulting simplex has vertex pairs with second
coordinates zero before the cut and one after it. Zero weights permit
adjacent prism pieces to agree on their common face. Under any monotone
simplex operator, consecutive weights in each fiber aggregate compatibly
with this split. This gives a route to extend the prism map over the
realization colimit. The product with the compact interval must preserve
the relevant quotient topology.

[Prism.lean](Prism.lean) checks the continuous split by clipping cumulative
weights with min and max. The split preserves each vertex weight, has
interval marginal weights (t) and (1-t), and its positive support is
ordered in the product poset. The formulas telescope on consecutive
intervals. The weights define a checked continuous map into the standard simplex on
vertex pairs. Each point has chain support in the product order. Next
identify this chain-supported model with the realization and prove
naturality under monotone vertex maps.


The split is also uniquely determined by the row marginals and the lower
column total. At each cut, if every earlier upper weight vanishes, the
lower mass through the cut equals the full mass through it. Otherwise
ordered support forces every later lower weight to vanish, so the lower
mass through the cut equals the full lower total. In either case it is
the smaller of the two totals. Lean now checks that pushforward by a monotone vertex map preserves chain
support and both marginals, and therefore commutes with the split. The
next step is to identify the chain-supported model with geometric realization.


[ChainRealization.lean](ChainRealization.lean) checks the continuous map
from the realization of the simplicial set of monotone strings in a finite
poset to its chain-supported weights. On a simplex the map pushes weights
forward along the vertex labels. The composition law for the standard
simplex maps makes these charts natural. The realization map is their
adjoint under Mathlib's realization–singular adjunction. The map now checks on each standard-simplex chart and is surjective. A
preimage is the chart indexed by the increasing enumeration of the nonzero
support, with the original weights restricted to that enumeration.
The inverse topology is now verified by compactness.


The pointwise left Kan extension description now gives a checked cover
of every realization point by standard-simplex charts. The chart maps
satisfy the gluing identity for every simplex operator. The injectivity proof uses this identity to remove zero weights and then
aggregate repeated labels through the chart enumerating the image support.
The finite cover by support charts makes the realization compact. Lean
checks that the continuous bijection to the Hausdorff weight space is
closed, hence a homeomorphism.


[RealizedPrism.lean](RealizedPrism.lean) identifies the simplicial product
of a standard simplex and the interval with the monotone strings in the
product of their vertex orders. This gives a continuous comparison map
from the ordinary prism to the realized simplicial prism. Its weights
at each endpoint are supported on the corresponding copy of the input
vertices. To check the module locally, compile ChainRealization.lean and
Prism.lean as MO393635.ChainRealization and MO393635.Prism on LEAN_PATH.
The comparison now commutes with every simplex operator. This follows
from naturality of chain coordinates and preservation of the weight split
under monotone pushforward. Both endpoint inclusion laws now check. For the extension over the
realization colimit, curry the prism maps on charts into the compact-open
space of paths. Use the realization–singular adjunction to descend the
curried maps, then uncurry using local compactness of the interval. The chart cover checks the endpoints of the resulting homotopy. This
construction is now verified in Lean, and [Sphere.lean](Sphere.lean)
uses it to obtain a homotopy equivalence of the tuple realization with
the vertex-tuple realization. The sphere comparison remains. Aggregate
weights on equal labels to map to the ordinary boundary simplex. The
section uses the increasing enumeration of positive support. On a
chart, homotope by appending an increasing list of its labels, scaling
the original weights by `1 - t` and the appended aggregate weights by
`t`. Under a simplex operator, zero weights and repeated labels are
removed by chart gluing. The omitted label stays absent throughout.


The aggregation map to the ordinary boundary simplex now checks on all
realization charts. It is continuous by adjunction and surjective by
enumerating the nonzero support in increasing order. That enumeration
omits any coordinate that vanishes on the target point. The increasing representatives now give a checked continuous section.
Two increasing charts with the same aggregate weights agree after removing
zero weights. Continuity follows from the finite cover by increasing
charts, since on each compact chart the section is the realized chart map.
The remaining comparison is the concatenation homotopy.


Lean checks the local concatenation construction for any two tuples with
a common omitted label. Its continuous weights interpolate between the
two original charts, and the interpolation commutes with monotone
operators on either block. To globalize it, choose the increasing
enumeration of each tuple's full label set. Precomposition gives an
inclusion of these label sets and the second block's weights push forward
compatibly with that inclusion.


The increasing-label homotopy now descends to the full realization and
gives a checked homotopy equivalence of the algebraic singular realization
with the ordinary simplex boundary in universe zero. The exact upstream
statement was fetched again and its blob verified. It asks for
`Scheme.{u}` in arbitrary universe `u` and the unit sphere in
`EuclideanSpace ℝ (Fin (n + 1))` for positive `n`. The two remaining
comparisons are the boundary-to-sphere homeomorphism and compatibility
of geometric realization with the universe lift. Mathlib's gauge
rescaling theorem can identify the frontier of a bounded convex set
with the unit sphere once the affine hyperplane is identified with
Euclidean space and its interior is shown nonempty.


[BoundarySphere.lean](BoundarySphere.lean) checks the required homeomorphism
from the boundary of the topological `(n + 1)`-simplex to the unit sphere
in `EuclideanSpace ℝ (Fin (n + 1))`. Deleting the first coordinate
identifies the simplex with a compact convex region in that Euclidean
space. Interior points satisfy all inequalities strictly, so the simplex
boundary maps to the region's frontier. Gauge rescaling sends this frontier
to the unit sphere. The arbitrary-universe comparison remains.


[Universe.lean](Universe.lean) checks that the coefficient-ring comparison
commutes with simplex operators and that the geometric realization
commutes with degreewise lifting. The latter follows from the equivalence
of simplex indexing categories and preservation of colimits by the
topological universe lift. [Solution.lean](Solution.lean) composes the
comparisons for the exact arbitrary-universe statement.

The [single-file submission](../../proofs/mo-393635.lean) concatenates
Simplex, Prism, ChainRealization, RealizedPrism, Sphere, BoundarySphere,
Universe and Solution with local imports removed, uses the pinned
statement import, and adds the platform's `OMA.solution` declaration.
The unmodified upstream lint and checker accepted Git blob
`5774a213f90323e4df3254a5f1af9dab6f2f0097` with SHA-256
`eae5ccc5e7a6147ddc58a8afcffd1604473ae4c8e2baa80c8b440e0105e2626e`.
The axiom audit reported propext, Classical.choice and Quot.sound.
At upstream `124813dc976fc2c3767be7a02dccbcd3c0361f90` the statement
and checker inputs matched and the proof path was absent. The refreshed
competition reads showed only the original statement PR and no pending
proof receipt. The submitted bytes match [receipt 36379](https://lefttosolve.com/r/36379),
which is queued.
