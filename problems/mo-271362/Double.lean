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

/-- Two forced affine charts with a nonprincipal intersection rule out every
finite affine cover with principal pairwise intersections. -/
theorem no_principal_affine_cover {X : Scheme} [PreirreducibleSpace X]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x y : X) (hx : x ∈ U) (hy : y ∈ V)
    (minU : ∀ W : X.Opens, x ∈ W → U ≤ W)
    (minV : ∀ W : X.Opens, y ∈ W → V ≤ W)
    (foldU : X ⟶ U) (foldV : X ⟶ V)
    (retU : U.ι ≫ foldU = 𝟙 (U : Scheme))
    (retV : V.ι ≫ foldV = 𝟙 (V : Scheme))
    (hnonprincipal : ¬ ∃ f : X.presheaf.obj (Opposite.op U), X.basicOpen f = U ⊓ V) :
    ¬ ∃ (n : ℕ) (W : Fin n → X.Opens),
      (∀ i, IsAffineOpen (W i)) ∧ iSup W = ⊤ ∧
        ∀ i j, ∃ f : X.presheaf.obj (Opposite.op (W i)), X.basicOpen f = W i ⊓ W j := by
  rintro ⟨n, W, hW, hcover, hprincipal⟩
  have hxcover : x ∈ iSup W := hcover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  have hycover : y ∈ iSup W := hcover.symm ▸ (show y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxcover
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hycover
  have ei : U = W i :=
    affineOpen_eq_of_retract hU (hW i) (minU _ hi) ⟨x, hx⟩ foldU retU
  have ej : V = W j :=
    affineOpen_eq_of_retract hV (hW j) (minV _ hj) ⟨y, hy⟩ foldV retV
  apply hnonprincipal
  exact (congrArg₂ (fun A B : X.Opens =>
    ∃ f : X.presheaf.obj (Opposite.op A), X.basicOpen f = A ⊓ B) ei ej).mpr
      (hprincipal i j)

section Gluing

open CategoryTheory.Limits

variable {X : Scheme} (W : X.Opens)

private def doubleOverlap (i j : Bool) : X.Opens :=
  if i = j then ⊤ else W

private theorem doubleOverlap_symm (i j : Bool) :
    doubleOverlap W i j = doubleOverlap W j i := by
  simp [doubleOverlap, eq_comm]

private theorem doubleOverlap_rotate (i j l : Bool) :
    doubleOverlap W i j ⊓ doubleOverlap W i l =
      doubleOverlap W j l ⊓ doubleOverlap W j i := by
  cases i <;> cases j <;> cases l <;> simp [doubleOverlap]

private noncomputable def doubleTransition (i j l : Bool) :
    pullback (doubleOverlap W i j).ι (doubleOverlap W i l).ι ⟶
      pullback (doubleOverlap W j l).ι (doubleOverlap W j i).ι :=
  (isPullback_opens_inf (doubleOverlap W i j) (doubleOverlap W i l)).isoPullback.inv ≫
    (X.isoOfEq (doubleOverlap_rotate W i j l)).hom ≫
      (isPullback_opens_inf (doubleOverlap W j l) (doubleOverlap W j i)).isoPullback.hom

private theorem doubleTransition_fst (i j l : Bool) :
    doubleTransition W i j l ≫ pullback.fst _ _ ≫ (doubleOverlap W j l).ι =
      pullback.fst _ _ ≫ (doubleOverlap W i j).ι := by
  simp [doubleTransition]
  rw [← X.homOfLE_ι inf_le_left, ← Category.assoc, IsPullback.isoPullback_inv_fst]

/-- Two copies of a scheme glued by the identity on the common open. -/
noncomputable def doubleGlueData : Scheme.GlueData where
  J := Bool
  U _ := X
  V ij := doubleOverlap W ij.1 ij.2
  f i j := (doubleOverlap W i j).ι
  f_id i := by
    cases i <;> exact (Scheme.topIso X).isIso_hom
  t i j := (X.isoOfEq (doubleOverlap_symm W i j)).hom
  t_id i := by simp
  t' i j l := doubleTransition W i j l
  t_fac i j l := by
    apply (cancel_mono (doubleOverlap W j i).ι).1
    simp only [Category.assoc, Scheme.isoOfEq_hom_ι]
    rw [← pullback.condition, doubleTransition_fst]
  cocycle i j l := by
    apply (cancel_mono (pullback.fst (doubleOverlap W i j).ι
      (doubleOverlap W i l).ι ≫ (doubleOverlap W i j).ι)).1
    simp only [Category.assoc, doubleTransition_fst, Category.id_comp]
  f_open _ _ := inferInstance

/-- The fold map is the identity on both copies of the original scheme. -/
noncomputable def doubleFold : (doubleGlueData W).glued ⟶ X := by
  fapply Multicoequalizer.desc
  · exact fun _ => 𝟙 X
  rintro ⟨i, j⟩
  change (doubleOverlap W i j).ι ≫ 𝟙 X =
    ((X.isoOfEq (doubleOverlap_symm W i j)).hom ≫ (doubleOverlap W j i).ι) ≫ 𝟙 X
  simp

@[simp, reassoc] theorem doubleFold_ι (i : Bool) :
    (doubleGlueData W).ι i ≫ doubleFold W = 𝟙 X :=
  Multicoequalizer.π_desc _ _ _ _ _

instance double_ι_isOpenImmersion (i : Bool) : IsOpenImmersion ((doubleGlueData W).ι i) :=
  (doubleGlueData W).ι_isOpenImmersion i

/-- Pulling the other chart back along a chart inclusion recovers the gluing open. -/
theorem double_preimage_other_chart (i j : Bool) (hij : i ≠ j) :
    (doubleGlueData W).ι i ⁻¹ᵁ ((doubleGlueData W).ι j).opensRange = W := by
  ext x
  change (∃ y : X, (doubleGlueData W).ι j y = (doubleGlueData W).ι i x) ↔ x ∈ W
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := ((doubleGlueData W).ι_eq_iff i j x y).mp hy.symm
    have hz' : (doubleOverlap W i j).ι z = x := hz
    have hm : x ∈ Set.range (doubleOverlap W i j).ι := ⟨z, hz'⟩
    rw [Scheme.Opens.range_ι] at hm
    change x ∈ (W : Set X)
    simpa [doubleOverlap, hij] using hm
  · intro hx
    have hx' : x ∈ doubleOverlap W i j := by simpa [doubleOverlap, hij] using hx
    let z : (doubleOverlap W i j : Scheme) := ⟨x, hx'⟩
    let y : X := ((doubleGlueData W).t i j ≫ (doubleGlueData W).f j i) z
    refine ⟨y, ?_⟩
    exact (((doubleGlueData W).ι_eq_iff i j x y).mpr ⟨z, rfl, rfl⟩).symm

theorem double_charts_cover :
    (⨆ i : Bool, ((doubleGlueData W).ι i).opensRange) = ⊤ :=
  (doubleGlueData W).openCover.iSup_opensRange

set_option backward.isDefEq.respectTransparency false in
theorem double_glue_condition :
    W.ι ≫ (doubleGlueData W).ι true = W.ι ≫ (doubleGlueData W).ι false := by
  have h := (doubleGlueData W).glue_condition false true
  change (X.isoOfEq (doubleOverlap_symm W false true)).hom ≫
      (doubleOverlap W true false).ι ≫ (doubleGlueData W).ι true =
    (doubleOverlap W false true).ι ≫ (doubleGlueData W).ι false at h
  rw [← Category.assoc, Scheme.isoOfEq_hom_ι] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The image of the shared nonempty open is dense in the double. -/
theorem double_preirreducible [PreirreducibleSpace X] (hne : (W : Set X).Nonempty) :
    PreirreducibleSpace (doubleGlueData W).glued := by
  let D := doubleGlueData W
  let j := W.ι ≫ D.ι false
  have hd : Dense (W : Set X) := W.isOpen.dense hne
  have hchart (i : Bool) : Set.range (D.ι i) ⊆ closure (Set.range j) := by
    have hi : W.ι ≫ D.ι i = j := by
      cases i
      · rfl
      · exact double_glue_condition W
    have himage : D.ι i '' (W : Set X) = Set.range j := by
      rw [← hi]
      change D.ι i '' (W : Set X) = Set.range (D.ι i ∘ W.ι)
      rw [Set.range_comp, Scheme.Opens.range_ι]
    rw [← himage]
    rintro _ ⟨x, rfl⟩
    exact image_closure_subset_closure_image (D.ι i).continuous ⟨x, hd x, rfl⟩
  have hclosure : closure (Set.range j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, y, rfl⟩ := D.ι_jointly_surjective x
    exact hchart i ⟨y, rfl⟩
  have : PreirreducibleSpace (W : Scheme) := W.ι.isOpenEmbedding.preirreducibleSpace
  have hp : IsPreirreducible (Set.range j) := by
    rw [← Set.image_univ]
    exact PreirreducibleSpace.isPreirreducible_univ.image j j.continuous.continuousOn
  exact ⟨hclosure ▸ hp.closure⟩

set_option backward.isDefEq.respectTransparency false in
/-- Doubling an affine scheme with a point whose only open neighborhood is
the whole scheme forces the gluing open to occur as a pairwise intersection. -/
theorem double_no_principal_affine_cover [IsAffine X] [PreirreducibleSpace X]
    (x : X) (hlocal : ∀ U : X.Opens, x ∈ U → U = ⊤)
    (hne : (W : Set X).Nonempty)
    (hnonprincipal : ¬ ∃ f : X.presheaf.obj (Opposite.op (⊤ : X.Opens)),
      X.basicOpen f = W) :
    ¬ ∃ (n : ℕ) (U : Fin n → (doubleGlueData W).glued.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ iSup U = ⊤ ∧
        ∀ i j, ∃ f : (doubleGlueData W).glued.presheaf.obj (Opposite.op (U i)),
          (doubleGlueData W).glued.basicOpen f = U i ⊓ U j := by
  let D := doubleGlueData W
  let incl (i : Bool) : X ⟶ D.glued := (doubleGlueData W).ι i
  have (i : Bool) : IsOpenImmersion (incl i) := double_ι_isOpenImmersion W i
  let C (i : Bool) := (incl i).opensRange
  let fold (i : Bool) : D.glued ⟶ C i := doubleFold W ≫ (incl i).isoOpensRange.hom
  have hretract (i : Bool) : (C i).ι ≫ fold i = 𝟙 (C i : Scheme) := by
    apply (cancel_epi (incl i).isoOpensRange.hom).1
    have he : (incl i).isoOpensRange.hom ≫ (C i).ι = incl i :=
      (incl i).isoOpensRange_hom_ι
    have hf : incl i ≫ doubleFold W = 𝟙 X := doubleFold_ι W i
    calc
      (incl i).isoOpensRange.hom ≫ (C i).ι ≫ fold i = incl i ≫ fold i := by
        rw [← Category.assoc, he]
      _ = (incl i).isoOpensRange.hom ≫ 𝟙 (C i : Scheme) := by
        change incl i ≫ (doubleFold W ≫ (incl i).isoOpensRange.hom) = _
        rw [← Category.assoc, hf, Category.id_comp, Category.comp_id]
  have hmin (i : Bool) (U : D.glued.Opens) (hx : incl i x ∈ U) : C i ≤ U := by
    have hu := hlocal ((incl i) ⁻¹ᵁ U) hx
    have h := (incl i).image_preimage_eq_opensRange_inf U
    rw [hu, Scheme.Hom.image_top_eq_opensRange] at h
    exact inf_eq_left.mp h.symm
  have hn : ¬ ∃ f : D.glued.presheaf.obj (Opposite.op (C false)),
      D.glued.basicOpen f = C false ⊓ C true := by
    rintro ⟨f, hf⟩
    let j := incl false
    have htop : j ⁻¹ᵁ C false = ⊤ := j.preimage_opensRange
    have hinter : j ⁻¹ᵁ (C false ⊓ C true) = W := by
      rw [Scheme.Hom.preimage_inf, htop, top_inf_eq]
      exact double_preimage_other_chart W false true (by decide)
    have hg : X.basicOpen (j.app (C false) f) = W := by
      rw [← j.preimage_basicOpen, hf, hinter]
    apply hnonprincipal
    exact (congrArg (fun U : X.Opens =>
      ∃ s : X.presheaf.obj (Opposite.op U), X.basicOpen s = W) htop).mp
      ⟨j.app (C false) f, hg⟩
  have : PreirreducibleSpace D.glued := double_preirreducible W hne
  exact no_principal_affine_cover (isAffineOpen_opensRange (incl false))
    (isAffineOpen_opensRange (incl true)) (incl false x) (incl true x)
    ⟨x, rfl⟩ ⟨x, rfl⟩ (hmin false) (hmin true)
    (fold false) (fold true) (hretract false) (hretract true) hn

set_option backward.isDefEq.respectTransparency false in
theorem double_chart_affineHom [IsAffine X] (hW : IsAffineOpen W) (i : Bool) :
    IsAffineHom ((doubleGlueData W).ι i) := by
  let incl (j : Bool) : X ⟶ (doubleGlueData W).glued := (doubleGlueData W).ι j
  have (j : Bool) : IsOpenImmersion (incl j) := double_ι_isOpenImmersion W j
  let U (j : Bool) := (incl j).opensRange
  change IsAffineHom (incl i)
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsAffineHom) U (double_charts_cover W)
  intro j
  have : IsAffine (U j) := isAffineOpen_opensRange (incl j)
  have hpre : IsAffineOpen (incl i ⁻¹ᵁ U j) := by
    by_cases hij : i = j
    · subst j
      rw [(incl i).preimage_opensRange]
      exact isAffineOpen_top X
    · rw [show incl i ⁻¹ᵁ U j = W from double_preimage_other_chart W i j hij]
      exact hW
  have : IsAffine (incl i ⁻¹ᵁ U j) := hpre
  infer_instance

theorem double_compactSpace [IsAffine X] : CompactSpace (doubleGlueData W).glued := by
  let D := doubleGlueData W
  have : Finite D.openCover.I₀ := inferInstanceAs (Finite Bool)
  have (i : D.openCover.I₀) : CompactSpace (D.openCover.X i) := inferInstanceAs (CompactSpace X)
  exact D.openCover.compactSpace

set_option backward.isDefEq.respectTransparency false in
theorem double_affine_diagonal [IsAffine X] (hW : IsAffineOpen W) :
    IsAffineHom (pullback.diagonal (terminal.from (doubleGlueData W).glued)) := by
  let D := doubleGlueData W
  let incl (i : Bool) : X ⟶ D.glued := (doubleGlueData W).ι i
  have (i : Bool) : IsOpenImmersion (incl i) := double_ι_isOpenImmersion W i
  have (i : Bool) : IsAffineHom (incl i) := double_chart_affineHom W hW i
  let U (i : Bool) := (incl i).opensRange
  apply isAffineHom_diagonal_iff.mpr
  intro _ _ V _ V' _ hV hV'
  have : IsAffineHom V.ι := by
    apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsAffineHom) U (double_charts_cover W)
    intro i
    have : IsAffine (U i) := isAffineOpen_opensRange (incl i)
    have hpre : IsAffineOpen (V.ι ⁻¹ᵁ U i) := by
      apply (V.ι.isAffineOpen_iff_of_isOpenImmersion).mp
      rw [V.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
      rw [← (incl i).image_preimage_eq_opensRange_inf V]
      exact ((incl i).isAffineOpen_iff_of_isOpenImmersion).mpr (hV.preimage (incl i))
    have : IsAffine (V.ι ⁻¹ᵁ U i) := hpre
    infer_instance
  have h := (V.ι.isAffineOpen_iff_of_isOpenImmersion).mpr (hV'.preimage V.ι)
  rwa [V.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h

end Gluing

end MO271362
