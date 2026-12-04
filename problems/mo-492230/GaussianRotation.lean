import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

namespace MO492230

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

abbrev ComplexRow (d : ℕ) := EuclideanSpace ℂ (Fin d)

noncomputable def packRow {d : ℕ} (x : Fin d → ℝ × ℝ) : ComplexRow d :=
  WithLp.toLp 2 (fun j => Complex.equivRealProd.symm (x j))

private theorem measurable_packRow {d : ℕ} : Measurable (@packRow d) := by
  refine (MeasurableEquiv.toLp 2 _).measurable.comp
    (measurable_pi_lambda _ fun j =>
      Complex.measurableEquivRealProd.symm.measurable.comp (measurable_pi_apply j))

private def flattenRow {d : ℕ} (x : Fin d → ℝ × ℝ) (i : Σ _ : Fin d, Fin 2) : ℝ :=
  ![(x i.1).1, (x i.1).2] i.2

private theorem measurable_flattenRow {d : ℕ} : Measurable (@flattenRow d) := by
  apply measurable_pi_lambda
  intro i
  obtain ⟨j, k⟩ := i
  fin_cases k
  · exact measurable_fst.comp (measurable_pi_apply j)
  · exact measurable_snd.comp (measurable_pi_apply j)

private theorem flattenRow_map {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin d => μ.prod μ).map flattenRow =
      Measure.pi fun _ : Σ _ : Fin d, Fin 2 => μ := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply measurable_flattenRow (MeasurableSet.univ_pi hs)]
  have he : flattenRow ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin d => s ⟨i, 0⟩ ×ˢ s ⟨i, 1⟩) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Sigma.forall, Set.mem_prod]
    constructor
    · exact fun h i => ⟨h i 0, h i 1⟩
    · intro h i j
      fin_cases j
      · exact (h i).1
      · exact (h i).2
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.prod_prod, Fin.prod_univ_two]

private noncomputable def rowBasis (d : ℕ) : OrthonormalBasis (Σ _ : Fin d, Fin 2) ℝ (ComplexRow d) :=
  Pi.orthonormalBasis (fun _ => Complex.orthonormalBasisOneI)

private theorem packRow_eq_basis_sum {d : ℕ} (x : Fin d → ℝ × ℝ) :
    packRow x = ∑ i, flattenRow x i • rowBasis d i := by
  rw [(rowBasis d).sum_repr_symm (WithLp.toLp 2 (flattenRow x))]
  apply (rowBasis d).repr.injective
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext
  rintro ⟨i, j⟩
  change Complex.orthonormalBasisOneI.repr (Complex.equivRealProd.symm (x i)) j = _
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases j <;> rfl

private theorem map_pack_std (d : ℕ) :
    (Measure.pi fun _ : Fin d => (gaussianReal 0 1).prod (gaussianReal 0 1)).map packRow =
      stdGaussian (ComplexRow d) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis (rowBasis d), ← flattenRow_map]
  have hs : Measurable (fun x : (Σ _ : Fin d, Fin 2) → ℝ => ∑ i, x i • rowBasis d i) := by
    fun_prop
  rw [Measure.map_map hs measurable_flattenRow]
  congr 1
  funext x
  exact packRow_eq_basis_sum x

private noncomputable def halfScale : ℝ := Real.sqrt (1/2)

private theorem halfScale_pos : 0 < halfScale := by unfold halfScale; positivity

private theorem gaussianReal_map_halfScale :
    (gaussianReal 0 1).map (fun x => halfScale * x) = gaussianReal 0 (1/2) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  change halfScale ^ 2 = ↑(1/2 : ℝ≥0)
  rw [halfScale, Real.sq_sqrt (by norm_num)]
  norm_num

noncomputable def gaussianRowLaw (d : ℕ) : Measure (ComplexRow d) :=
  (Measure.pi fun _ : Fin d => gaussianCoordinate).map packRow

theorem gaussianRowLaw_eq_scaledStd (d : ℕ) :
    gaussianRowLaw d = (stdGaussian (ComplexRow d)).map (fun x => halfScale • x) := by
  let s : ℝ → ℝ := fun x => halfScale * x
  let S : ℝ × ℝ → ℝ × ℝ := Prod.map s s
  have hs : Measurable s := by unfold s; fun_prop
  have hm : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map S = gaussianCoordinate := by
    change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map s s) = _
    rw [← Measure.map_prod_map _ _ hs hs]
    have h : (gaussianReal 0 1).map s = gaussianReal 0 (1/2) := gaussianReal_map_halfScale
    rw [h]
    rfl
  have hpi : (Measure.pi fun _ : Fin d => (gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun x i => S (x i)) = Measure.pi fun _ : Fin d => gaussianCoordinate := by
    rw [← hm]
    exact Measure.pi_map_pi (μ := fun _ : Fin d => (gaussianReal 0 1).prod (gaussianReal 0 1))
      (f := fun _ => S) (fun _ => (hs.prodMap hs).aemeasurable)
  have hS : Measurable (fun (x : Fin d → ℝ × ℝ) i => S (x i)) :=
    measurable_pi_lambda _ fun j => (hs.prodMap hs).comp (measurable_pi_apply j)
  rw [gaussianRowLaw, ← hpi, ← map_pack_std, Measure.map_map measurable_packRow hS,
    Measure.map_map (by fun_prop) measurable_packRow]
  congr 1
  funext x
  apply PiLp.ext
  intro j
  change (Complex.equivRealProd.symm (halfScale * (x j).1, halfScale * (x j).2)) =
    halfScale • (Complex.equivRealProd.symm (x j))
  simp [Complex.equivRealProd_symm_apply, Complex.real_smul]
  ring

private noncomputable def realIsometry {d : ℕ} (U : ComplexRow d ≃ₗᵢ[ℂ] ComplexRow d) :
    ComplexRow d ≃ₗᵢ[ℝ] ComplexRow d where
  toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
  norm_map' := U.norm_map

/-- The row law is invariant under every complex-linear isometric change of basis. -/
theorem gaussianRowLaw_map_isometry {d : ℕ} (U : ComplexRow d ≃ₗᵢ[ℂ] ComplexRow d) :
    (gaussianRowLaw d).map U = gaussianRowLaw d := by
  let V := realIsometry U
  change (gaussianRowLaw d).map V = _
  rw [gaussianRowLaw_eq_scaledStd, Measure.map_map V.continuous.measurable (by fun_prop)]
  have he : V ∘ (fun x : ComplexRow d => halfScale • x) =
      (fun x : ComplexRow d => halfScale • x) ∘ V := by
    funext x
    exact V.map_smul halfScale x
  rw [he, ← Measure.map_map (by fun_prop) V.continuous.measurable, stdGaussian_map]

noncomputable def normalizeRow {d : ℕ} (x : ComplexRow d) : ComplexRow d :=
  ‖x‖⁻¹ • x

theorem measurable_normalizeRow {d : ℕ} : Measurable (@normalizeRow d) := by
  unfold normalizeRow
  fun_prop

theorem norm_normalizeRow {d : ℕ} {x : ComplexRow d} (hx : x ≠ 0) : ‖normalizeRow x‖ = 1 := by
  rw [normalizeRow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem normalizeRow_isometry {d : ℕ} (U : ComplexRow d ≃ₗᵢ[ℂ] ComplexRow d)
    (x : ComplexRow d) : normalizeRow (U x) = U (normalizeRow x) := by
  change normalizeRow (realIsometry U x) = realIsometry U (normalizeRow x)
  rw [normalizeRow, normalizeRow, (realIsometry U).norm_map, map_smul]

private theorem exists_basis_head {m : ℕ} (u : ComplexRow (m+1)) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (m+1)) ℂ (ComplexRow (m+1)), b 0 = u := by
  let s : Set (Fin (m+1)) := {0}
  have hw : Orthonormal ℂ (s.domRestrict (fun _ => u)) := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    simp [s, hij, inner_self_eq_norm_sq_to_K, hu]
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (mem_singleton _)⟩

/-- A fixed unit direction has the same normalized Gaussian projection
law as the first coordinate. -/
theorem gaussianRow_projection_law {m : ℕ} (u : ComplexRow (m+1)) (hu : ‖u‖ = 1) :
    (gaussianRowLaw (m+1)).map (fun x => ‖inner ℂ u (normalizeRow x)‖) =
      (gaussianRowLaw (m+1)).map (fun x => ‖normalizeRow x 0‖) := by
  obtain ⟨b, hb⟩ := exists_basis_head u hu
  have he : (fun x => ‖inner ℂ u (normalizeRow x)‖) =
      (fun x => ‖normalizeRow x 0‖) ∘ b.repr := by
    funext x
    change ‖inner ℂ u (normalizeRow x)‖ = ‖normalizeRow (b.repr x) 0‖
    rw [normalizeRow_isometry, b.repr_apply_apply, hb]
  have hm : Measurable (fun (x : ComplexRow (m+1)) => ‖normalizeRow x 0‖) :=
    ((PiLp.continuous_apply 2 _ 0).measurable.comp measurable_normalizeRow).norm
  rw [he, ← Measure.map_map hm b.repr.continuous.measurable, gaussianRowLaw_map_isometry]

private noncomputable def energies {d : ℕ} (x : ComplexRow d) (i : Fin d) : ℝ := ‖x i‖ ^ 2

private theorem measurable_energies {d : ℕ} : Measurable (@energies d) :=
  measurable_pi_lambda _ fun i => ((PiLp.continuous_apply 2 _ i).measurable.norm).pow_const _

private theorem energyAngle_fst_eq (z : ℝ × ℝ) :
    (gaussianEnergyAngle z).1 = ‖Complex.equivRealProd.symm z‖ ^ 2 := by
  change (Real.sqrt (z.1^2 + z.2^2))^2 = _
  rw [Real.sq_sqrt (by positivity), Complex.sq_norm]
  rcases z with ⟨x, y⟩
  simp [Complex.normSq_apply, pow_two]

theorem gaussianRowLaw_map_energies (d : ℕ) :
    (gaussianRowLaw d).map energies = Measure.pi fun _ : Fin d => expMeasure 1 := by
  let f := fun z : Fin d → ℝ × ℝ =>
    (fun i => (gaussianEnergyAngle (z i)).1, fun i => (gaussianEnergyAngle (z i)).2)
  have hf : Measurable f := by
    apply Measurable.prodMk
    · exact measurable_pi_lambda _ fun i =>
        measurable_gaussianEnergyAngle.fst.comp (measurable_pi_apply i)
    · exact measurable_pi_lambda _ fun i =>
        measurable_gaussianEnergyAngle.snd.comp (measurable_pi_apply i)
  have he : (@energies d) ∘ packRow = Prod.fst ∘ f := by
    funext z i
    exact (energyAngle_fst_eq (z i)).symm
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ico 0 1)) :=
    ⟨by simp [Real.volume_Ico]⟩
  rw [gaussianRowLaw, Measure.map_map measurable_energies measurable_packRow, he,
    ← Measure.map_map measurable_fst hf]
  change ((Measure.pi fun _ : Fin d => gaussianCoordinate).map f).map Prod.fst = _
  rw [show (Measure.pi fun _ : Fin d => gaussianCoordinate).map f = _ from gaussianRow_map_energyAngle d,
    Measure.map_fst_prod, measure_univ, one_smul]

private theorem normalized_head_eq_energy_ratio {m : ℕ} (x : ComplexRow (m+1)) :
    ‖normalizeRow x 0‖ = Real.sqrt (energies x 0 / ∑ j, energies x j) := by
  rw [show (∑ j, energies x j) = ‖x‖^2 from (EuclideanSpace.norm_sq_eq x).symm,
    energies, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  change ‖(‖x‖⁻¹ : ℝ) • x 0‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    div_eq_mul_inv, mul_comm]

noncomputable def exponentialHeadRatio {m : ℕ} (p : ℝ × (Fin m → ℝ)) : ℝ :=
  Real.sqrt (p.1 / (p.1 + ∑ j, p.2 j))

theorem gaussianRow_head_law (m : ℕ) :
    (gaussianRowLaw (m+1)).map (fun x => ‖normalizeRow x 0‖) =
      ((expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1)).map
        exponentialHeadRatio := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (0 : Fin (m+1))
  have hr : Measurable (@exponentialHeadRatio m) := by
    unfold exponentialHeadRatio
    exact (measurable_fst.div (measurable_fst.add
      (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd))).sqrt
  have heq : (fun x : ComplexRow (m+1) => ‖normalizeRow x 0‖) =
      exponentialHeadRatio ∘ (e : _ → _) ∘ energies := by
    funext x
    rw [normalized_head_eq_energy_ratio]
    change Real.sqrt (energies x 0 / ∑ j, energies x j) =
      Real.sqrt (energies x 0 / (energies x 0 + ∑ j : Fin m, energies x j.succ))
    rw [Fin.sum_univ_succ]
  rw [heq, ← Measure.map_map hr (e.measurable.comp measurable_energies),
    ← Measure.map_map e.measurable measurable_energies, gaussianRowLaw_map_energies]
  have he := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (m+1) => expMeasure 1) 0).map_eq
  change ((Measure.pi (fun _ : Fin (m+1) => expMeasure 1)).map e).map exponentialHeadRatio = _
  rw [he]

instance (d : ℕ) : IsProbabilityMeasure (gaussianRowLaw d) := by
  have : IsProbabilityMeasure gaussianCoordinate := by unfold gaussianCoordinate; infer_instance
  exact Measure.isProbabilityMeasure_map measurable_packRow.aemeasurable

private theorem ae_gaussianRow_ne_zero (m : ℕ) :
    ∀ᵐ x ∂gaussianRowLaw (m+1), x ≠ 0 := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have he : ∀ᵐ e ∂(gaussianRowLaw (m+1)).map energies, 0 < e 0 := by
    rw [gaussianRowLaw_map_energies]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (m+1) => expMeasure 1) 0).ae
      ae_exp_positive
  rw [ae_map_iff measurable_energies.aemeasurable (measurableSet_lt measurable_const
    (measurable_pi_apply 0))] at he
  filter_upwards [he] with x hx hzero
  subst x
  simp [energies] at hx

noncomputable def gaussianGramMagnitude {d : ℕ} (p : ComplexRow d × ComplexRow d) : ℝ :=
  ‖inner ℂ (normalizeRow p.1) (normalizeRow p.2)‖

theorem measurable_gaussianGramMagnitude {d : ℕ} : Measurable (@gaussianGramMagnitude d) := by
  unfold gaussianGramMagnitude
  exact ((measurable_normalizeRow.comp measurable_fst).inner
    (measurable_normalizeRow.comp measurable_snd)).norm

/-- After conditioning on the first row, rotation gives the first-coordinate
law for the Gram magnitude. -/
theorem gaussianGramMagnitude_law (m : ℕ) :
    ((gaussianRowLaw (m+1)).prod (gaussianRowLaw (m+1))).map gaussianGramMagnitude =
      ((expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1)).map
        exponentialHeadRatio := by
  let μ := gaussianRowLaw (m+1)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_gaussianGramMagnitude, ← gaussianRow_head_law m]
  have hprod := lintegral_prod (μ := μ) (ν := μ) (fun p => f (gaussianGramMagnitude p))
    (hf.comp measurable_gaussianGramMagnitude).aemeasurable
  rw [hprod]
  calc
    _ = ∫⁻ _x, (∫⁻ t, f t ∂μ.map (fun x => ‖normalizeRow x 0‖)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_gaussianRow_ne_zero m] with x hx
      have hm : Measurable (fun (y : ComplexRow (m+1)) => ‖inner ℂ (normalizeRow x) (normalizeRow y)‖) :=
        (measurable_normalizeRow.const_inner (𝕜 := ℂ) (c := normalizeRow x)).norm
      change (∫⁻ y, f ‖inner ℂ (normalizeRow x) (normalizeRow y)‖ ∂μ) = _
      rw [← lintegral_map hf hm, gaussianRow_projection_law _ (norm_normalizeRow hx)]
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem gaussianGram_inverse_moment (m : ℕ) :
    let μ := (gaussianRowLaw (m+1)).prod (gaussianRowLaw (m+1))
    (∀ᵐ p ∂μ, 0 < gaussianGramMagnitude p) ∧
      Integrable (fun p => (gaussianGramMagnitude p)⁻¹) μ ∧
      (∫ p, (gaussianGramMagnitude p)⁻¹ ∂μ) ≤ 2 * Real.sqrt (m+1 : ℕ) := by
  let μ := (gaussianRowLaw (m+1)).prod (gaussianRowLaw (m+1))
  let ν := (expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1)
  have he : μ.map gaussianGramMagnitude = ν.map exponentialHeadRatio :=
    gaussianGramMagnitude_law m
  have hr : Measurable (@exponentialHeadRatio m) := by
    unfold exponentialHeadRatio
    exact (measurable_fst.div (measurable_fst.add
      (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd))).sqrt
  have hi : Measurable (fun x : ℝ => x⁻¹) := measurable_id.inv
  obtain ⟨hp, hint, hmean⟩ := normalized_exp_product_inverse_moment m
  change (∀ᵐ p ∂ν, 0 < exponentialHeadRatio p) at hp
  change Integrable (fun p => (exponentialHeadRatio p)⁻¹) ν at hint
  change (∫ p, (exponentialHeadRatio p)⁻¹ ∂ν) ≤ _ at hmean
  have hpos : ∀ᵐ x ∂ν.map exponentialHeadRatio, 0 < x :=
    (ae_map_iff hr.aemeasurable (measurableSet_lt measurable_const measurable_id)).mpr hp
  have hν : Integrable (fun x : ℝ => x⁻¹) (ν.map exponentialHeadRatio) :=
    (integrable_map_measure hi.aestronglyMeasurable hr.aemeasurable).mpr hint
  refine ⟨?_, ?_, ?_⟩
  · exact (ae_map_iff measurable_gaussianGramMagnitude.aemeasurable
      (measurableSet_lt measurable_const measurable_id)).mp (he ▸ hpos)
  · exact (integrable_map_measure hi.aestronglyMeasurable
      measurable_gaussianGramMagnitude.aemeasurable).mp (he ▸ hν)
  · change (∫ p, (gaussianGramMagnitude p)⁻¹ ∂μ) ≤ _
    rw [← integral_map measurable_gaussianGramMagnitude.aemeasurable hi.aestronglyMeasurable,
      he, integral_map hr.aemeasurable hi.aestronglyMeasurable]
    exact hmean

end MO492230
