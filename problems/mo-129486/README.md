# MO 129486 — Essential values of linear images

The [cached statement](sources/statement.lean) is the upstream Git blob
`71ccf955cf6fc0e1025b59562a6d7034c39e813a` screened at `f7d7a94f8a`.
The original question is [on MathOverflow](https://mathoverflow.net/questions/129486/is-there-a-better-function-linear-or-even-a-projection).

## A sufficient condition in every target dimension

Let K = f(X) be compact and suppose y is essential for φ ∘ f with
perturbation radius ε. Suppose the fiber K ∩ φ⁻¹(y) is covered by finitely
many pairwise disjoint relatively open subsets Uᵢ of K, with φ on each Uᵢ
equal to an affine map Aᵢ(z) = Lᵢz + bᵢ. Then some Lᵢ ∘ f has an essential
value. Compactness is needed only for K, so the argument allows arbitrary
topological X.

If K outside the union of the Uᵢ is nonempty, its φ-image is compact and
has positive distance from y. Choose 0 < 2δ < ε with 2δ also smaller than
this distance. If the complement is empty, the bound 2δ < ε suffices.
All z with ‖φ(z) − y‖ ≤ 2δ thus belong to the union.

Assume that y − bᵢ is inessential for every Lᵢ ∘ f. For each i, take a
continuous hᵢ within δ of Lᵢ ∘ f everywhere, avoiding y − bᵢ. On
f⁻¹(Uᵢ) add to φ ∘ f the correction hᵢ − Lᵢ ∘ f multiplied by a continuous
cutoff of ‖φ ∘ f − y‖ which is 1 up to δ and 0 from 2δ on. Elsewhere leave
φ ∘ f as it is. The formula is continuous on each f⁻¹(Uᵢ). At a point
outside their union, ‖φ ∘ f − y‖ > 2δ, so the cutoff vanishes on a
neighborhood and the map is continuous there as well. The perturbation is everywhere
less than δ. At distance at most δ from y it equals hᵢ + bᵢ and avoids y.
At distance greater than δ the correction is too small to reach y. This
contradicts essentiality.

In particular, take a finite polyhedral subdivision with affine branches.
If K meets the fiber only inside full-dimensional cells, their interiors
provide the Uᵢ. Essential values contain an open ball around each essential
value, by translating each perturbation and shrinking the radius.
Consequently this criterion also applies whenever the image of the bending
set intersected with K has empty interior. The missing step for the
general claim is finding suitable approximations with such a bending-set
image. Ambient subdivision faces can have dimension at least n and their
affine images can contain open sets in the target.

## Compact images of Hausdorff dimension below n + 1

The original conclusion holds if K = f(X) is compact and its
(n + 1)-dimensional Hausdorff measure is zero. This includes every compact
image of Hausdorff dimension strictly below n + 1.

Fix a mesh size small enough that linear interpolation of φ at the
vertices of any translate of the mesh approximates φ uniformly on K
within ε/4. Use the triangulation obtained by dividing the ambient space
into cubes and subdividing each cube by the order of its coordinates.
Uniform continuity on a fixed compact neighborhood of K gives the bound,
since each interpolated value is a convex combination of vertex values
at distance at most the simplex diameter. Write ψ for the interpolant
after choosing the translation.

For any unit normal v, almost every parallel hyperplane
{z : ⟨v,z⟩ = t} meets K in a set of zero n-dimensional Hausdorff measure.
To see this directly, cover K for each j by balls of diameters d ≤ 2⁻ʲ
with sum of dⁿ⁺¹ at most 2⁻ʲ. At level t the cost of the induced cover
of the slice is at most the sum of dⁿ over balls whose projection
interval contains t. The integral of that sum is at most 2⁻ʲ because
each interval has length at most d. Summing over j gives a finite integral,
so the costs tend to zero almost everywhere while the diameters tend
to zero. This is the null-measure case of the
[Eilenberg inequality](https://www.dml.cz/manakin/handle/10338.dmlcz/702476).

Each facet of the untranslated triangulation lies in a fixed hyperplane.
Under translation by a vector a, its height changes by ⟨v,a⟩. The
translations producing an exceptional height form a Lebesgue null set
by Fubini, and there are countably many facets. Choose a translation
outside their union. Every facet then meets K in a set of zero
n-dimensional Hausdorff measure. On each facet ψ is affine and hence
Lipschitz. Thus the ψ-image of K intersected with the entire skeleton
has zero n-dimensional Hausdorff measure and contains no open ball.

Since ψ ∘ f lies within ε/4 of φ ∘ f, the ε/4 ball about y consists of
essential values of ψ ∘ f. Indeed, any perturbation of ψ ∘ f within
ε/2, translated by y minus the proposed value, is within ε of φ ∘ f.
Choose a value in that ball outside the ψ-image of the skeleton.
Its fiber on K lies in the interiors of the finitely many simplices
that meet K. The separated affine fiber argument gives the required
linear map on the original f.

The remaining case includes compact images with positive
(n + 1)-dimensional Hausdorff measure. In that case the slicing estimate
can leave a skeleton image with interior, so the argument needs another
way to move the essential fiber off the facets.
