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
