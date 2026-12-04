namespace MO492230
open MeasureTheory ProbabilityTheory OMA.S_mo_492230

private noncomputable def rowScore {n d : ℕ} (w : Edge n → ℝ)
    (x : Fin n → ComplexRow d) : ℝ :=
  best w (fun e => (inner ℂ (x e.val.2) (x e.val.1)).arg)

private theorem measurable_rowScore {n d : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Measurable (@rowScore n d w) := by
  apply (continuous_best w hw).measurable.comp
  exact measurable_pi_lambda _ fun e =>
    Complex.measurable_arg.comp ((measurable_pi_apply e.val.2).inner
      (𝕜 := ℂ) (measurable_pi_apply e.val.1))

private theorem rowScore_eq {n d : ℕ} (w : Edge n → ℝ) (x : Fin n → ComplexRow d) :
    rowScore w x = best w (gramPhase fun i j => x i j) := rfl

private theorem rowScore_normalize {n d : ℕ} (w : Edge n → ℝ) (x : Fin n → ComplexRow d)
    (hx : ∀ i, x i ≠ 0) : rowScore w (fun i => -normalizeRow (x i)) = rowScore w x := by
  unfold rowScore
  congr 1
  funext e
  rw [inner_neg_left, inner_neg_right, neg_neg]
  let r : ℝ := ‖x e.val.2‖⁻¹
  let s : ℝ := ‖x e.val.1‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (hx _))
  have hs : 0 < s := inv_pos.mpr (norm_pos_iff.mpr (hx _))
  change (inner ℂ (r • x e.val.2) (s • x e.val.1)).arg = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left, inner_smul_right]
  let z := inner ℂ (x e.val.2) (x e.val.1)
  change (((starRingEnd ℂ) (r : ℂ)) * ((s : ℂ) * z)).arg = z.arg
  rw [show (starRingEnd ℂ) (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r,
    ← mul_assoc, ← Complex.ofReal_mul]
  exact Complex.arg_real_mul _ (mul_pos hr hs)

private theorem expectedOpt_eq_ideal {n m : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    expectedOpt (m+1) w = ∫ u, idealScore w u ∂uniformCoordinatesLaw n m := by
  let G := gaussianRowLaw (m+1)
  let μ : Measure (Fin n → ComplexRow (m+1)) := Measure.pi fun _ => G
  let a : ComplexRow (m+1) → ComplexRow (m+1) := fun x => -normalizeRow x
  let A : (Fin n → ComplexRow (m+1)) → Fin n → ComplexRow (m+1) := fun x i => a (x i)
  let P : Sample n (m+1) → Fin n → ComplexRow (m+1) := fun s i => packRow (s i)
  have ha : Measurable a := measurable_normalizeRow.neg
  have hA : Measurable A := measurable_pi_lambda _ fun i => ha.comp (measurable_pi_apply i)
  have hP : Measurable P := measurable_pi_lambda _ fun i =>
    measurable_packRow.comp (measurable_pi_apply i)
  have hscore : Measurable (@rowScore n (m+1) w) := measurable_rowScore w hw
  have hμ : (law n (m+1)).map P = μ :=
    Measure.pi_map_pi (f := fun _ : Fin n => packRow) (fun _ => measurable_packRow.aemeasurable)
  have hν : (uniformCoordinatesLaw n m).map idealRows = μ.map A := by
    rw [idealRows_law]
    exact (Measure.pi_map_pi (μ := fun _ : Fin n => G)
      (f := fun _ => a) (fun _ => ha.aemeasurable)).symm
  have hnonzero : ∀ᵐ x ∂μ, ∀ i, x i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => G) i).quasiMeasurePreserving.ae (ae_gaussianRow_ne_zero m)
  have hraw (s : Sample n (m+1)) :
      best w (gramPhase fun i j => (⟨(s i j).1, (s i j).2⟩ : ℂ)) = rowScore w (P s) := by
    rw [rowScore_eq]
    rfl
  have hideal (u : UniformCoordinates n m) : idealScore w u = rowScore w (idealRows u) :=
    (rowScore_eq w (idealRows u)).symm
  simp only [expectedOpt, hraw, hideal]
  rw [← integral_map hP.aemeasurable hscore.aestronglyMeasurable, hμ,
    ← integral_map measurable_idealRows.aemeasurable hscore.aestronglyMeasurable,
    hν, integral_map hA.aemeasurable hscore.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hnonzero] with x hx
  exact (rowScore_normalize w x hx).symm

end MO492230
namespace MO492230
open MeasureTheory ProbabilityTheory OMA.S_mo_492230

private theorem abs_best_le {n : ℕ} (w φ : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    |best w φ| ≤ ∑ e, w e := by
  apply abs_le.mpr
  constructor
  · have hθ : inBox (fun _ : Fin n => 0) :=
      fun _ => ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
    refine le_trans ?_ (score_le_best w φ hw _ hθ)
    unfold score
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [← mul_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (hw e)
  · apply csSup_le (score_set_nonempty w φ)
    rintro _ ⟨θ, _, rfl⟩
    exact score_upper w φ hw θ

private theorem idealScore_integrable {n m : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Integrable (idealScore (m := m) w) (uniformCoordinatesLaw n m) := by
  have he (u : UniformCoordinates n m) : idealScore w u = rowScore w (idealRows u) :=
    (rowScore_eq w (idealRows u)).symm
  have hm : Measurable (idealScore (m := m) w) := by
    rw [show idealScore (m := m) w = rowScore w ∘ idealRows from funext he]
    exact (measurable_rowScore w hw).comp measurable_idealRows
  have : IsProbabilityMeasure (uniformCoordinatesLaw n m) := by
    unfold uniformCoordinatesLaw
    infer_instance
  refine Integrable.mono' (integrable_const (∑ e, w e)) hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun u => abs_best_le w _ hw

theorem quadrature_error : type_of% @OMA.S_mo_492230.main := by
  intro n m J K hJ hK w hw
  rw [expectedOpt_eq_ideal w hw]
  apply ideal_expectation_grid_error hJ hK w hw (idealScore_integrable w hw)
  · rw [ae_all_iff]
    exact fun e => (idealGram_inverse_moment (m := m) e).1
  · exact fun e => (idealGram_inverse_moment (m := m) e).2.1
  · exact fun e => (idealGram_inverse_moment (m := m) e).2.2

end MO492230

theorem OMA.solution : type_of% @OMA.S_mo_492230.main := MO492230.quadrature_error

