import MO393635.Sphere

open Set Metric
open scoped BigOperators

namespace AlgebraicSimplex

abbrev EuclideanCoordinates (k : ℕ) := EuclideanSpace ℝ (Fin k)

noncomputable def coordinateSum (k : ℕ) : EuclideanCoordinates k →L[ℝ] ℝ :=
  ∑ i : Fin k, PiLp.proj 2 (fun _ : Fin k => ℝ) i

@[simp] theorem coordinateSum_apply {k : ℕ} (x : EuclideanCoordinates k) :
    coordinateSum k x = ∑ i, x i := by
  simp [coordinateSum]

def simplexRegion (k : ℕ) : Set (EuclideanCoordinates k) :=
  {x | (∀ i, 0 ≤ x i) ∧ coordinateSum k x ≤ 1}

theorem simplexRegion_eq (k : ℕ) :
    simplexRegion k = (⋂ i : Fin k, (fun x : EuclideanCoordinates k => x i) ⁻¹' Ici 0) ∩
      (coordinateSum k) ⁻¹' Iic 1 := by
  ext x
  simp [simplexRegion]

theorem simplexRegion_convex (k : ℕ) : Convex ℝ (simplexRegion k) := by
  rw [simplexRegion_eq]
  exact (convex_iInter fun i => convex_halfSpace_ge
    (PiLp.proj 2 (fun _ : Fin k => ℝ) i).toLinearMap.isLinear 0).inter
    (convex_halfSpace_le (coordinateSum k).toLinearMap.isLinear 1)

theorem simplexRegion_closed (k : ℕ) : IsClosed (simplexRegion k) := by
  rw [simplexRegion_eq]
  exact (isClosed_iInter fun i => isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_Iic.preimage (coordinateSum k).continuous)

noncomputable def dropFirst (k : ℕ) : stdSimplex ℝ (Fin (k + 1)) ≃ₜ simplexRegion k where
  toFun w := ⟨WithLp.toLp 2 (fun i => w i.succ), fun i => w.property.1 i.succ, by
    rw [coordinateSum_apply]
    have hw := w.property.2
    rw [Fin.sum_univ_succ] at hw
    change (∑ i : Fin k, w.val i.succ) ≤ 1
    linarith [w.property.1 0]⟩
  invFun x := ⟨Fin.cases (1 - coordinateSum k x.val) (fun i => x.val i), by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sub_nonneg.mpr x.property.2
    · exact x.property.1 j, by
    rw [Fin.sum_univ_succ]
    simp [coordinateSum_apply]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change 1 - coordinateSum k (WithLp.toLp 2 (fun j => w j.succ)) = w 0
    rw [coordinateSum_apply]
    have hw := w.property.2
    rw [Fin.sum_univ_succ] at hw
    exact sub_eq_of_eq_add hw.symm
  right_inv x := by
    apply Subtype.ext
    exact WithLp.toLp_ofLp _ _
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm.continuous.comp
    exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const.sub ((coordinateSum k).continuous.comp continuous_subtype_val)
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val

theorem coordinateSum_surjective (n : ℕ) : Function.Surjective (coordinateSum (n + 1)) := by
  intro r
  refine ⟨WithLp.toLp 2 (Pi.single (0 : Fin (n + 1)) r), ?_⟩
  rw [coordinateSum_apply]
  change ∑ i, Pi.single (0 : Fin (n + 1)) r i = r
  simp

theorem interior_simplexRegion (n : ℕ) :
    interior (simplexRegion (n + 1)) =
      {x | (∀ i, 0 < x i) ∧ coordinateSum (n + 1) x < 1} := by
  rw [simplexRegion_eq, interior_inter, interior_iInter_of_finite]
  have hcoord (i : Fin (n + 1)) :
      interior ((fun x : EuclideanCoordinates (n + 1) => x i) ⁻¹' Ici 0) =
        (fun x : EuclideanCoordinates (n + 1) => x i) ⁻¹' Ioi 0 := by
    rw [← IsOpenMap.preimage_interior_eq_interior_preimage
      (PiLp.isOpenMap_apply 2 (fun _ : Fin (n + 1) => ℝ) i) (PiLp.continuous_apply 2 _ i)
      (Ici (0 : ℝ)), interior_Ici]
  simp_rw [hcoord]
  rw [← IsOpenMap.preimage_interior_eq_interior_preimage
    ((coordinateSum (n + 1)).isOpenMap (coordinateSum_surjective n))
    (coordinateSum (n + 1)).continuous (Iic (1 : ℝ)), interior_Iic]
  ext x
  simp

theorem simplexRegion_interior_nonempty (n : ℕ) :
    (interior (simplexRegion (n + 1))).Nonempty := by
  rw [interior_simplexRegion]
  refine ⟨WithLp.toLp 2 (fun _ => 1 / ((n : ℝ) + 2)), ?_⟩
  refine ⟨fun _ => by change 0 < 1 / ((n : ℝ) + 2); positivity, ?_⟩
  rw [coordinateSum_apply]
  change (∑ _ : Fin (n + 1), 1 / ((n : ℝ) + 2)) < 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_one_div]
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem simplexRegion_isCompact (k : ℕ) : IsCompact (simplexRegion k) := by
  have hc : CompactSpace (simplexRegion k) := (dropFirst k).compactSpace
  exact isCompact_iff_compactSpace.mpr hc

theorem dropFirst_mem_frontier {n : ℕ} (w : stdSimplex ℝ (Fin (n + 1 + 1))) :
    (∃ i, w i = 0) ↔ (dropFirst (n + 1) w).val ∈ frontier (simplexRegion (n + 1)) := by
  let x := dropFirst (n + 1) w
  rw [frontier, (simplexRegion_closed (n + 1)).closure_eq, interior_simplexRegion]
  change (∃ i, w i = 0) ↔ x.val ∈ simplexRegion (n + 1) ∧
    ¬ ((∀ i, 0 < x.val i) ∧ coordinateSum (n + 1) x.val < 1)
  have he : coordinateSum (n + 1) x.val = 1 - w 0 := by
    have hh := w.property.2
    rw [Fin.sum_univ_succ] at hh
    change coordinateSum (n + 1) (WithLp.toLp 2 (fun i => w i.succ)) = _
    rw [coordinateSum_apply]
    change (∑ i : Fin (n + 1), w.val i.succ) = 1 - w.val 0
    linarith
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨x.property, fun hx => ?_⟩
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      rw [he, h, sub_zero] at hx
      exact lt_irrefl _ hx.2
    · intro h
      have hh := hx.1 j
      change 0 < w j.succ at hh
      exact hh.ne' h
  · rintro ⟨_, hx⟩
    by_contra hn
    push Not at hn
    apply hx
    refine ⟨fun j => lt_of_le_of_ne (w.property.1 j.succ) (Ne.symm (hn j.succ)), ?_⟩
    rw [he]
    exact sub_lt_self _ (lt_of_le_of_ne (w.property.1 0) (Ne.symm (hn 0)))

noncomputable def boundaryFrontierHomeomorph (n : ℕ) :
    SimplexBoundary (n + 1) ≃ₜ frontier (simplexRegion (n + 1)) where
  toFun w := ⟨(dropFirst (n + 1) w.val).val, (dropFirst_mem_frontier w.val).mp w.property⟩
  invFun x := by
    have hx : x.val ∈ simplexRegion (n + 1) := by
      have hf := frontier_subset_closure x.property
      rwa [(simplexRegion_closed (n + 1)).closure_eq] at hf
    let w := (dropFirst (n + 1)).symm ⟨x.val, hx⟩
    refine ⟨w, (dropFirst_mem_frontier w).mpr ?_⟩
    simp [w, x.property]
  left_inv w := by
    apply Subtype.ext
    exact (dropFirst (n + 1)).symm_apply_apply w.val
  right_inv x := by
    apply Subtype.ext
    exact congrArg (fun y : simplexRegion (n + 1) => y.val) ((dropFirst (n + 1)).apply_symm_apply _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((dropFirst (n + 1)).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (dropFirst (n + 1)).symm.continuous.comp
    exact continuous_subtype_val.subtype_mk _

noncomputable def boundarySphereHomeomorph (n : ℕ) :
    SimplexBoundary (n + 1) ≃ₜ sphere (0 : EuclideanCoordinates (n + 1)) 1 := by
  let h := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (simplexRegion_convex (n + 1)) (simplexRegion_interior_nonempty n)
    (simplexRegion_isCompact (n + 1)).isBounded
  exact (boundaryFrontierHomeomorph n).trans
    ((Classical.choose h).image _ |>.trans (Homeomorph.setCongr (Classical.choose_spec h).2.2))

end AlgebraicSimplex
