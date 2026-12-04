import OMAStatements.S_mo_368169

namespace OMA.S_mo_368169
open scoped Topology

/-- A continuous map with continuous local sections induces the quotient topology. -/
theorem coinduced_eq_of_local_sections {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (charts : ∀ y : Y, ∃ U : Set Y, y ∈ U ∧ IsOpen U ∧
      ∃ s : U → X, Continuous s ∧ ∀ u : U, f (s u) = u.val) :
    TopologicalSpace.coinduced f (inferInstance : TopologicalSpace X) =
      (inferInstance : TopologicalSpace Y) := by
  apply le_antisymm (continuous_iff_coinduced_le.mp hf)
  apply TopologicalSpace.le_def.mpr
  intro V hV
  have hopen : IsOpen (f ⁻¹' V) := isOpen_coinduced.mp hV
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨U, hyU, hU, s, hs, hright⟩ := charts y
  let W : Set Y := Subtype.val '' (s ⁻¹' (f ⁻¹' V))
  have hW : IsOpen W := hU.isOpenMap_subtype_val _ (hopen.preimage hs)
  have hyW : y ∈ W := ⟨⟨y, hyU⟩, by simpa only [Set.mem_preimage, hright] using hy, rfl⟩
  apply Filter.mem_of_superset (hW.mem_nhds hyW)
  rintro _ ⟨u, hu, rfl⟩
  simpa only [Set.mem_preimage, hright] using hu

/-- An ordered basis of a plane supplies a frame mapping to that plane. -/
theorem columnSpace_surjective (F : Type*) [Field F] (n k : ℕ) :
    Function.Surjective (columnSpace (F := F) (n := n) (k := k)) := by
  intro W
  let b := Module.finBasisOfFinrankEq F W.val W.property
  let A : Matrix (Fin n) (Fin k) F := fun i j => (b j : Fin n → F) i
  have hcols : Set.range A.col = W.val.subtype '' Set.range b := by
    change Set.range (W.val.subtype ∘ b) = _
    exact Set.range_comp _ _
  have hspan : Submodule.span F (Set.range A.col) = W.val := by
    rw [hcols, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hrank : A.rank = k := by
    rw [A.rank_eq_finrank_span_cols, hspan]
    exact W.property
  exact ⟨⟨A, hrank⟩, Subtype.ext hspan⟩

/-- Each standard wedge coordinate of a frame is its corresponding row minor. -/
theorem wedgeCoordinates_columns {F : Type*} [Field F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) F) (s : Set.powersetCard (Fin n) k) :
    wedgeCoordinates (exteriorPower.ιMulti F k A.col) s =
      (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  change (Module.Basis.coord ((Pi.basisFun F (Fin n)).exteriorPower k) s) _ = _
  rw [exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1

theorem frameWedge_ne_zero {F : Type*} [Field F] {n k : ℕ} (A : Frames F n k) :
    exteriorPower.ιMulti F k A.val.col ≠ 0 := by
  have hcols : LinearIndependent F A.val.col := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin k) = Module.finrank F (Submodule.span F (Set.range A.val.col))
    rw [Fintype.card_fin, ← A.val.rank_eq_finrank_span_cols, A.property]
  let e : Fin k ↪o Fin k := (OrderIso.refl (Fin k)).toOrderEmbedding
  let s := Set.powersetCard.ofFinEmbEquiv e
  have h := (exteriorPower.ιMulti_family_linearIndependent_field (n := k) hcols).ne_zero s
  simpa [exteriorPower.ιMulti_family, s, e, Function.comp_def] using h

/-- The nonzero wedge of the columns represents the Plücker point of their span. -/
theorem plucker_columnSpace {F : Type*} [Field F] {n k : ℕ} (A : Frames F n k) :
    plucker (columnSpace A) =
      Projectivization.mk F (exteriorPower.ιMulti F k A.val.col) (frameWedge_ne_zero A) := by
  apply Projectivization.submodule_injective
  let W := (columnSpace A).val
  let v := exteriorPower.ιMulti F k A.val.col
  have hmem : v ∈ (plucker (columnSpace A)).submodule := by
    unfold plucker
    rw [Projectivization.submodule_mk'']
    let c : Fin k → W := fun j => ⟨A.val.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    exact ⟨exteriorPower.ιMulti F k c, exteriorPower.map_apply_ιMulti W.subtype c⟩
  rw [Projectivization.submodule_mk]
  symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
  rw [Projectivization.finrank_submodule, finrank_span_singleton (frameWedge_ne_zero A)]

/-- The row minor polynomial evaluates to the corresponding wedge coordinate. -/
noncomputable def minorPolynomial (F : Type*) [Field F] {n k : ℕ}
    (s : Set.powersetCard (Fin n) k) : MvPolynomial (Fin n × Fin k) F :=
  (Matrix.of fun i j : Fin k =>
    MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s i, j)).det

theorem eval_minorPolynomial {F : Type*} [Field F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) F) (s : Set.powersetCard (Fin n) k) :
    MvPolynomial.eval (fun i => A i.1 i.2) (minorPolynomial F s) =
      wedgeCoordinates (exteriorPower.ιMulti F k A.col) s := by
  rw [minorPolynomial, RingHom.map_det, wedgeCoordinates_columns]
  congr 1
  ext i j
  simp [Matrix.map_apply]

/-- Scaling all inputs multiplies a homogeneous evaluation by a single power. -/
theorem eval_scaled {F σ : Type*} [Field F] {p : MvPolynomial σ F} {d : ℕ}
    (hp : p.IsHomogeneous d) (a : F) (x : σ → F) :
    MvPolynomial.eval (fun i => a * x i) p = a ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hm]
  ac_rfl

/-- Pulling a projective basic open back along the frame map gives a frame basic open. -/
theorem continuous_columnSpace {F : Type*} [Field F] {n k : ℕ} :
    Continuous[framesZariski F n k, TopologicalSpace.induced plucker (projectiveZariski F n k)]
      columnSpace := by
  rw [continuous_induced_rng]
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨p, d, hp, rfl⟩
  let q := MvPolynomial.aeval (minorPolynomial F (n := n) (k := k)) p
  let U : Set (Matrix (Fin n) (Fin k) F) := { A | MvPolynomial.eval (fun i => A i.1 i.2) q ≠ 0 }
  have hopen : IsOpen[matrixZariski F n k] U := TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, rfl⟩
  convert hopen.preimage continuous_induced_dom using 1
  ext A
  change MvPolynomial.eval (wedgeCoordinates (plucker (columnSpace A)).rep) p ≠ 0 ↔
    MvPolynomial.eval (fun i => A.val i.1 i.2) q ≠ 0
  rw [plucker_columnSpace]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F _ (frameWedge_ne_zero A)
  rw [← ha]
  have hscale : wedgeCoordinates (a • exteriorPower.ιMulti F k A.val.col) =
      fun i => (a : F) * wedgeCoordinates (exteriorPower.ιMulti F k A.val.col) i := by
    change ((Pi.basisFun F (Fin n)).exteriorPower k).equivFun
      ((a : F) • exteriorPower.ιMulti F k A.val.col) = _
    rw [map_smul]
    rfl
  rw [hscale, eval_scaled hp, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ a.ne_zero)]
  change _ ↔ MvPolynomial.aeval (fun i => A.val i.1 i.2) q ≠ 0
  dsimp only [q]
  rw [MvPolynomial.comp_aeval_apply]
  simp only [MvPolynomial.aeval_eq_eval, eval_minorPolynomial]

end OMA.S_mo_368169
