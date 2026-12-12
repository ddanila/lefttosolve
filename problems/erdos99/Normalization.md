# A Lean proof of Erdős 99 H1 normalization

The official checker verified all three children against the staged
reduction. The target is
`Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1` at parent blob
`fd7ce05f02`. It suffices to rule out the hypotheses for large sets.
We use the [checked finite H2 inequality](../../proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H2.lean)
as an independent theorem, without assuming the parent's conclusion.

Let A be a finite unit-separated planar set, with triangle-free unit
contacts and with the diameter pairs a matching. Write D for its diameter.
Assume D ≥ 2. This suffices eventually since if D < 2 the open half-unit
disks are disjoint inside a disk of radius 5/2 about any point, so
the cardinality is at most 25.

We will strictly lengthen every contact and strictly shorten every diameter
by a sufficiently small perturbation. All remaining inequalities have
strict slack. This contradicts global diameter minimality.

## Signed rows and stresses

Use one row per unordered contact or diameter edge. Give a contact sign
+1 and a diameter sign −1. Write p for the placement, Δₑ for the endpoint
difference in either orientation, and σₑ for the sign. Put

    Rₑ u = 2 σₑ ⟨Δₑ p, Δₑ u⟩
    Qₑ(u,v) = σₑ ⟨Δₑ u, Δₑ v⟩.

The desired strict constraints on a displacement u are
Rₑ u + Qₑ(u,u) > 0. A stress is a vector λ ≥ 0 with λᵀR = 0.
Its quadratic form is the weighted sum of the Qₑ with coefficients λₑ.
Every nonzero stress has both signs of edge in its support, by testing
against p. The same definitions apply to any subset of the rows,
extending stresses by zero elsewhere.

### The positive contact network is connected on the support

Take any nonzero stress and discard vertices outside its support.
Every remaining vertex has a positive-weight contact, by equilibrium
and the matching condition. The straight contact graph is plane by
unit separation. Every diameter endpoint is strictly exposed, and
two disjoint diameter segments cross properly. Indeed the four endpoints
are in strictly convex position, and opposite sides of a convex
quadrilateral cannot both be diameters. Their sum is strictly less
than the sum of the diagonals by the triangle inequality at the crossing.

Each connected component of the positive contact graph has a diameter
endpoint. Otherwise testing equilibrium against p on that component
gives a positive sum of squared contact lengths equal to zero. Color
the positive diameter endpoints in hull order by component. Two colors
cannot alternate at four positions, since disjoint connected plane
networks cannot join alternating terminals in a disk. For the [Lean argument](ContactCrossing.lean), identify the plane with
the complex numbers and let the view of a directed edge ab from z be
the principal argument of (b−z)/(a−z). If the two paths are disjoint,
all these views have absolute value at most π/3 by the cosine rule.
For opposite path edges ab and cd the products of the two ratios on
the two sides below agree, and both sums lie strictly between −π and π.

    view(d,a,b) + view(a,c,d) = view(b,c,d) + view(c,a,b).

Sum over the pairs of edges. At an exposed terminal z, all directions
to the other path lie in one open semicircle, so the views add up to
the view of the endpoint chord. A diameter partner gives a center
direction for this semicircle. For alternating endpoints x,y,s,d
in counterclockwise order and paths xs and yd, this would give

    view(d,x,s) − view(y,x,s) = view(s,y,d) − view(x,y,d).

The left side is positive and the right side negative. Thus disjoint
paths are impossible.

In the collinear case there is a single
diameter pair and equilibrium summed over a component puts both ends
in the same component.

Here is the [checked component argument](ConnectedNetwork.lean).
Summing equilibrium on each component gives zero total weighted
diameter vector there. Take the component with the shortest linear
interval containing its terminal indices. Every gap would contain a
whole other component by nonalternation, contradicting minimality.
Hence this component occupies an interval. The interval spans at least
half a turn. A singleton cannot balance, and for a shorter span all
other vectors in the interval have strictly positive determinant
against the first. All vectors outside the interval then have strictly
negative determinant against the first. They sum to zero too, so no
outside vector exists. [BalancedBlocks](BalancedBlocks.lean) gives this
last argument for an arbitrary noncrossing coloring.

## Every stress has positive semidefinite quadratic form

Write L for the positive contact Laplacian and L⁺ for its inverse on
zero-sum vectors, extended by zero on constants. This exists by
connectivity. The [Lean construction](Network.lean) fixes the potential
at a vertex s instead. The operator taking h to Lh plus the constant
h(s) has trivial kernel. Summing its rows forces h(s) to vanish, then
the contact energy forces h to be constant. The operator is therefore
onto, and a balanced current produces a solution of the original
system. Only differences of potentials enter the transfer matrix, so
the choice of additive constant does not affect the result.

List the 2m positive diameter terminals cyclically as
pᵢ, using indices modulo 2m. Pairwise crossing gives partner i+m
for each i. Write wᵢ = wᵢ₊ₘ > 0 for the corresponding stress weight.
Write eᵢ for the coordinate vector at terminal i in the full vertex space.

If m = 1, set b = e₀ − e₁. Equilibrium in a coordinate with nonzero
diameter difference gives w₀ bᵀL⁺b = 1. Cauchy–Schwarz in contact
energy gives w₀(bᵀf)² ≤ fᵀLf for every scalar f. Hence assume m ≥ 2.

### A boundary matrix

For cyclic scalars z put (∂z)ᵢ = zᵢ − zᵢ₋₁. Let Bz be the full vector
of these currents at terminals, zero elsewhere. The columns of B are
eᵢ − eᵢ₊₁. Put K = BᵀL⁺B. Its off-diagonal entries are nonpositive.
Indeed let h = L⁺(eᵢ − eᵢ₊₁). If hⱼ > hⱼ₊₁ for j ≠ i, pick a level
strictly between those values. Each component strictly above that level
must contain the source i, by summing Lh on it. Likewise each component
strictly below contains sink i+1. For disjoint terminal pairs this gives
disjoint paths joining alternating endpoints i,j and i+1,j+1. For
adjacent pairs the inequality contradicts maximality at the source
or minimality at the sink.

Write J for the half-turn on cyclic indices. Define

    M = (1/2) ∂ᵀ diag(1/wᵢ) ∂ − (K + JᵀKJ)/2.

It kills constants and Mᵢⱼ ≥ 0 on all nonadjacent pairs. To see the
two other null vectors, form a polygon Z with edge increments

    Zᵢ − Zᵢ₋₁ = wᵢ (pᵢ − pᵢ₊ₘ).

Opposite increments cancel. Center Z so JZ = −Z. This is a strictly
convex polygon. For i < j < i+m the four terminals i,j,i+m,j+m are
in counterclockwise order, so the two oriented diameter vectors have
positive determinant. Each directed edge therefore has all other
vertices strictly to its left, by summing the determinants of the
following increments up to the opposite edge and then using closure.

Equilibrium gives Lp = BZ coordinatewise. Thus KZ = Bᵀp, whose ith
entry is pᵢ − pᵢ₊₁. Subtracting its half-turn and dividing by two
gives exactly (1/2) ∂ᵀ diag(1/wᵢ) ∂Z. This proves MZ = 0.

### Convex polygon lemma

For a strictly convex polygon Z, any symmetric matrix M killing affine
functions on its vertices and nonnegative on nonadjacent off-diagonal
entries is positive semidefinite.

Here is the [Lean-checked proof](PolygonEnergy.lean). Number the
vertices in boundary order. Given a height vector f, first subtract
an affine function matching its heights at the first and last vertices.
Then add a sufficiently large multiple of the signed distance to the
edge joining these two vertices, taken positive inside the polygon.
Neither operation changes the energy. The resulting heights are
nonnegative with both ends zero.

If any positive height remains, choose a maximal consecutive run of
positive heights. Let a and b be the zero vertices bounding it, and
let d be the signed area of the triangle with ordered vertices a,i,b,
as a function of vertex i. This is affine, positive inside the run,
zero at its endpoints, and negative outside the closed interval. Put
h = max(d,0). At each vertex i other than a,b the load (Mh)ᵢ is
nonnegative. Outside the interval only nonadjacent positive heights
contribute. Inside the interval replace h by h − d, which has the same
load and is supported strictly outside, again at nonadjacent vertices.

Set c to the minimum of fᵢ/hᵢ over the run and g = f − c h. Then g
is nonnegative and has fewer positive entries. Both f and g vanish at
a,b, so their scalar products with Mh are nonnegative. By symmetry,

    fᵀMf = gᵀMg + c (fᵀMh + gᵀMh) ≥ gᵀMg.

Induct on the number of positive entries, ending with the zero vector.
This also covers the case where the run fills the interior indices.

### Return to the contact graph

For arbitrary scalars t₀,…,tₘ₋₁ choose cyclic z with increments t on
the first half and −t on the second, centered so Jz = −z. Put
bᵢ = eᵢ − eᵢ₊ₘ and g = ∑ᵢ<ₘ tᵢ bᵢ = Bz. The polygon lemma gives

    gᵀL⁺g = zᵀKz ≤ ∑ᵢ<ₘ tᵢ²/wᵢ.

Now take tᵢ = wᵢ bᵢᵀf and h = L⁺g. Then
fᵀLh = gᵀf = ∑ tᵢ²/wᵢ ≥ hᵀLh. Expanding
0 ≤ (f − h)ᵀL(f − h) gives ∑ wᵢ(bᵢᵀf)² ≤ fᵀLf. Apply separately to the two coordinates.
The [checked proof](../../proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.R1.H1.lean)
constructs the network and polygon from the geometric hypotheses.
[Normals](Normals.lean) sorts the upper half of the diameter vectors by
decreasing real part and appends their opposites. For three terminals
in that cyclic order at least two consecutive turns of their normals
are positive. Comparing distances to the middle supporting line then
gives a positive turn of the three terminals themselves.

## A motion detected by at least one stress

Take any nonempty row set S that is the union of supports of stresses
on S. Add finitely many of them to get a stress positive on all of S.
Its contact graph on the v incident vertices is connected by the argument
above. The induced configuration on those vertices still has diameter D,
since some diameter is present. It satisfies all the hypotheses of H2,
even if it has extra contacts or diameters outside S. Hence

    |S| ≤ 2v − 3.

Here |S| counts unordered edges. Keep one representative for the
row map R and retain both weights in the stress form Q. Reversing
an edge leaves both its row and its angular speed unchanged. Identify
the plane with ℂ and set ωₑ(u) = Im(Δₑu / Δₑp). For u in ker R the
quotient is purely imaginary, so Δₑu = ωₑ(u) J Δₑp where J rotates
by a quarter turn.

Pin one incident vertex and all vertices outside the support. Consider

    ker R × im R → ℝ^|S| × pinned velocities
    (u, y) ↦ (ω(u) − y, pin(u)).

By rank-nullity the domain has the dimension of the entire velocity
space. The target has strictly smaller dimension since |S| + 2 < 2v.
Choose a nonzero kernel element. If ω(u) were zero, the velocity
would be constant on the connected support and the pins would give
u = 0 everywhere. Then y = 0 too, a contradiction. Thus ω(u) is
nonzero and equals R h for some h.

For the fully positive stress λ, the quarter turn gives

    2 Q(u, J h) = ∑ₑ λₑ ωₑ(u) (R h)ₑ = ∑ₑ λₑ ωₑ(u)² > 0.

The sums include both orientations when present. Since Q is positive
semidefinite, Q(u,u) = 0 would imply Q(u,J h) = 0 by testing the
quadratic on the line through u in direction J h. Hence Q(u,u) > 0.
[MotionRank](MotionRank.lean) isolates the dimension argument and the
[detecting-motion proof](../../proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.R1.H2.lean)
checks the geometric hypotheses, the pins and the mixed pairing.

## Turning motions into strict inequalities

Use a finite polynomial displacement u(t) = ∑ₖ≥1 tᵏ uₖ, choosing
coefficients successively. At the start of order k keep only rows S
whose coefficients at all earlier orders vanish. On these rows the
new coefficient vector is

    R_S uₖ + bₖ,       bₖ,ₑ = ∑ᵢ₌₁,…,ₖ₋₁ Qₑ(uᵢ,uₖ₋ᵢ).

Maintain the invariant that every stress λ on S annihilates each uᵢ
with 2i < k in the kernel sense, i.e. ∑ λₑ Qₑ(uᵢ,h) = 0 for all h.
It is vacuous at order one. Then λᵀbₖ is zero at odd orders. At even
orders it is the nonnegative energy of $u_{k/2}$ (the coefficient indexed
by k/2), since all other terms have a lower index in one slot.

By the finite-dimensional Farkas alternative, R_S uₖ + bₖ ≥ 0 is
feasible. Moreover it can be made strictly positive simultaneously
on every row outside T, the union of the supports of stresses on S
with λᵀbₖ = 0. The Lean proof eliminates one direction of the
row image at a time. Retain the rows with zero slope and pair every
lower bound with every upper bound, using positive multipliers to
cancel their slopes. Mark a pair strict if either input is strict.
A contradiction after elimination would therefore give a nonnegative
stress with negative pairing, or a zero pairing using a strict row.
The former contradicts the invariant and the latter the definition of T.
Rows of T must be
zero for every feasible choice by the defining stress equalities.

The next surviving set is precisely T. Any stress supported there
has zero pairing with bₖ by the vanishing of the new coefficient on T.
At even orders, semidefiniteness now puts $u_{k/2}$ in its kernel. This is
exactly the invariant required at order k+1.

If T is nonempty, use the preceding dimension argument on T. Perturb
the chosen uₖ by a sufficiently small multiple of the resulting motion
in ker R_T. This keeps all strict inequalities on S minus T, leaves
the equalities on T unchanged, and makes uₖ have positive energy for
at least one stress μ on T. Indeed its energy along this line is a
quadratic polynomial with positive leading term, so one can avoid its
zeros. No previously chosen coefficients are changed.

The surviving sets cannot stay equal to this same nonempty T through
order 2k. Otherwise μ would survive that order and the invariant at
order 2k+1 would force zero energy on uₖ. Since the sets are nested
and finite, they eventually become empty. In particular the count strictly decreases at every doubling until empty. Stop at that order. On each
row the first nonzero coefficient of its constraint polynomial is
positive, so one sufficiently small positive t satisfies every strict
constraint simultaneously. This proves the claimed perturbation.

## A configuration where the first order is insufficient

Take the origin and the four points $(\pm1,0),(0,\pm1)$. The contacts
are the spokes, and the two diameters form a matching. Along either
axis, adding the two first derivatives of spoke lengths gives the
first derivative of the associated diameter. Thus no first-order
motion can strictly improve all the constraints.

Keep the center fixed and move the four endpoints to
$(\pm(1-t^2/4),t)$ and $(t,\pm(1-t^2/4))$. Each squared spoke
length becomes $1+t^2/2+t^4/16$, and each old diameter has length
$2-t^2/2$ for small positive $t$. All other pair distances start at
$\sqrt{2}$, so they remain strictly between 1 and the new diameter
for sufficiently small $t$. This illustrates why retaining higher
orders matters even for the simplest nontrivial matched network.

## Verification status

The detecting-motion file includes the finite row count and stress
positivity proofs, so it only imports the merged parent and Mathlib.
The argument applies to arbitrary finite configurations and uses
exact real inequalities throughout. [PR #266215](https://github.com/lefttosolve2/open-math-agents/pull/266215)
merged on Dec 12. The enclosing
[proof #266593](https://github.com/lefttosolve2/open-math-agents/pull/266593) by @psykoescapes merged on Dec 12 at
20:26 UTC. Main `cb02f5fb46` contains its proof blob `15b9514221`,
so all three local children are covered. None had a receipt or PR.

On December 12 the stock checker also accepted the assembled original
normalization statement in 20.32 seconds with only `propext`,
`Classical.choice` and `Quot.sound`. Run
`problems/erdos99/assemble-normalization.sh` to emit that local regression
test on stdout. It imports the earlier parent and includes the reduction
body, H2 (which already contains H1) and H3. Keep the three checked children for this regression test.
