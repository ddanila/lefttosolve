import Mathlib

open AlgebraicGeometry CategoryTheory

namespace MO271362

/-- An affine chart that is a retract of an irreducible scheme admits no
strictly larger affine neighborhood in that scheme. -/
theorem affineOpen_eq_of_retract {X : Scheme} [PreirreducibleSpace X]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hle : U ≤ V)
    (hne : (U : Set X).Nonempty) (fold : X ⟶ U) (hfold : U.ι ≫ fold = 𝟙 (U : Scheme)) :
    U = V := by
  let j := X.homOfLE hle
  let g := V.ι ≫ fold
  have hj : j ≫ g = 𝟙 (U : Scheme) := by
    rw [← Category.assoc]
    exact (X.homOfLE_ι hle) ▸ hfold
  have : IsAffine U := hU
  have : IsAffine V := hV
  have : IsClosedImmersion (j ≫ g) := hj.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 (U : Scheme)))
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j g
  have : PreirreducibleSpace V := V.ι.isOpenEmbedding.preirreducibleSpace
  have hn : (Set.range j).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨j ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
  have hd : Dense (Set.range j) := j.isOpenEmbedding.isOpen_range.dense hn
  have hs : Set.range j = Set.univ := j.isClosedEmbedding.isClosed_range.closure_eq.symm.trans
    hd.closure_eq
  apply le_antisymm hle
  intro x hx
  obtain ⟨y, hy⟩ : ⟨x, hx⟩ ∈ Set.range j := by rw [hs]; trivial
  have hxy := congrArg (fun z : (V : Scheme) => V.ι z) hy
  change V.ι (j y) = x at hxy
  rw [← Scheme.Hom.comp_apply, show j ≫ V.ι = U.ι from X.homOfLE_ι hle] at hxy
  exact hxy ▸ y.property

end MO271362
