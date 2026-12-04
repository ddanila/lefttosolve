import OMAStatements.S_mo_492230
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace MO492230

open OMA.S_mo_492230 MeasureTheory Finset
open scoped ENNReal

noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw, Real.volume_Ico]

/-- A measurable total version of binIndex. Modulo only affects arguments
outside the unit interval. -/
noncomputable def roundBin {J : ℕ} (hJ : 0 < J) (x : ℝ) : Fin J :=
  ⟨⌊(J : ℝ) * x⌋₊ % J, Nat.mod_lt _ hJ⟩

theorem measurable_roundBin {J : ℕ} (hJ : 0 < J) : Measurable (roundBin hJ) := by
  let f : ℕ → Fin J := fun k => ⟨k % J, Nat.mod_lt _ hJ⟩
  exact (measurable_of_countable f).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

theorem roundBin_eq_binIndex {J : ℕ} (hJ : 0 < J) (x : ℝ) (hx : x ∈ Set.Ico 0 1) :
    roundBin hJ x = binIndex hJ x hx :=
  Fin.ext (Nat.mod_eq_of_lt (midpointRound_bin hJ hx))

theorem unitLaw_roundBin_singleton {J : ℕ} (hJ : 0 < J) (j : Fin J) :
    (unitLaw.map (roundBin hJ)) {j} = ENNReal.ofReal (1 / (J : ℝ)) := by
  rw [Measure.map_apply (measurable_roundBin hJ) (measurableSet_singleton _),
    unitLaw, Measure.restrict_apply ((measurable_roundBin hJ) (measurableSet_singleton _))]
  have heq : (roundBin hJ ⁻¹' {j}) ∩ Set.Ico (0 : ℝ) 1 =
      {x : ℝ | x ∈ Set.Ico 0 1 ∧ ⌊(J : ℝ) * x⌋₊ = j.val} := by
    ext x
    constructor
    · intro h
      obtain ⟨he, hx⟩ := h
      rw [Set.mem_preimage, Set.mem_singleton_iff, roundBin_eq_binIndex hJ x hx] at he
      exact ⟨hx, congrArg Fin.val he⟩
    · rintro ⟨hx, he⟩
      refine ⟨?_, hx⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, roundBin_eq_binIndex hJ x hx]
      exact Fin.ext he
  rw [heq, volume_bin hJ j]

abbrev UniformCoordinates (n m : ℕ) :=
  (Fin n → Fin m → ℝ) × (Fin n → Fin (m+1) → ℝ)

noncomputable def uniformCoordinatesLaw (n m : ℕ) : Measure (UniformCoordinates n m) :=
  (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => unitLaw).prod
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin (m+1) => unitLaw)

noncomputable def roundCoordinates {n m J : ℕ} (hJ : 0 < J) (u : UniformCoordinates n m) :
    Grids n m J :=
  (fun i j => roundBin hJ (u.1 i j), fun i j => roundBin hJ (u.2 i j))

private theorem measurable_roundRows {n k J : ℕ} (hJ : 0 < J) :
    Measurable (fun (u : Fin n → Fin k → ℝ) i j => roundBin hJ (u i j)) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    (measurable_roundBin hJ).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

theorem measurable_roundCoordinates {n m J : ℕ} (hJ : 0 < J) :
    Measurable (roundCoordinates (n := n) (m := m) hJ) :=
  (measurable_roundRows hJ).prodMap (measurable_roundRows hJ)

private theorem roundRows_map {n k J : ℕ} (hJ : 0 < J) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin k => unitLaw).map
      (fun (u : Fin n → Fin k → ℝ) i j => roundBin hJ (u i j)) =
      Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin k => unitLaw.map (roundBin hJ) := by
  let f : Fin n → (Fin k → ℝ) → (Fin k → Fin J) := fun _ u j => roundBin hJ (u j)
  have hf (i : Fin n) : AEMeasurable (f i) (Measure.pi fun _ : Fin k => unitLaw) :=
    (measurable_pi_lambda _ fun j => (measurable_roundBin hJ).comp (measurable_pi_apply j)).aemeasurable
  calc
    _ = Measure.pi (fun i => (Measure.pi fun _ : Fin k => unitLaw).map (f i)) :=
      Measure.pi_map_pi hf
    _ = _ := by
      apply congrArg Measure.pi
      funext i
      exact Measure.pi_map_pi (μ := fun _ : Fin k => unitLaw)
        (f := fun _ => roundBin hJ) (fun _ => (measurable_roundBin hJ).aemeasurable)

/-- Rounding the independent unit coordinates has the uniform law on Grids. -/
theorem roundCoordinates_map {n m J : ℕ} (hJ : 0 < J) :
    (uniformCoordinatesLaw n m).map (roundCoordinates hJ) =
      (Fintype.card (Grids n m J) : ℝ≥0∞)⁻¹ • Measure.count := by
  let ν := Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => unitLaw.map (roundBin hJ)
  let ξ := Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin (m+1) => unitLaw.map (roundBin hJ)
  let c := ENNReal.ofReal (1 / (J : ℝ))
  have hm : (uniformCoordinatesLaw n m).map (roundCoordinates hJ) = ν.prod ξ := by
    change (uniformCoordinatesLaw n m).map (Prod.map
      (fun (u : Fin n → Fin m → ℝ) i j => roundBin hJ (u i j))
      (fun (u : Fin n → Fin (m+1) → ℝ) i j => roundBin hJ (u i j))) = _
    rw [uniformCoordinatesLaw, ← Measure.map_prod_map _ _ (measurable_roundRows hJ)
      (measurable_roundRows hJ), roundRows_map, roundRows_map]
  have hsingle (a : Grids n m J) : (ν.prod ξ) {a} = (c^m)^n * (c^(m+1))^n := by
    rcases a with ⟨a, b⟩
    change (ν.prod ξ) {(a,b)} = _
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp [ν, ξ, c, Measure.pi_singleton, unitLaw_roundBin_singleton hJ]
  have hup : IsProbabilityMeasure (ν.prod ξ) := by
    rw [← hm]
    unfold uniformCoordinatesLaw
    exact Measure.isProbabilityMeasure_map (measurable_roundCoordinates hJ).aemeasurable
  have hc : (Fintype.card (Grids n m J) : ℝ≥0∞) * ((c^m)^n * (c^(m+1))^n) = 1 := by
    have hs := sum_measure_singleton (μ := ν.prod ξ) (s := (univ : Finset (Grids n m J)))
    simpa [hsingle, measure_univ] using hs
  have hn : Nonempty (Grids n m J) :=
    ⟨⟨fun _ _ => ⟨0, hJ⟩, fun _ _ => ⟨0, hJ⟩⟩⟩
  have hcard : (Fintype.card (Grids n m J) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hi := congrArg (fun q : ℝ≥0∞ => (Fintype.card (Grids n m J) : ℝ≥0∞)⁻¹ * q) hc
  rw [← mul_assoc, ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _), one_mul, mul_one] at hi
  rw [hm]
  apply Measure.ext_of_singleton
  intro a
  simpa [hsingle, Measure.smul_apply] using hi

theorem integral_roundCoordinates {n m J : ℕ} (hJ : 0 < J) (f : Grids n m J → ℝ) :
    ∫ u, f (roundCoordinates hJ u) ∂uniformCoordinatesLaw n m =
      (∑ g, f g) / (Fintype.card (Grids n m J) : ℝ) := by
  rw [← integral_map (measurable_roundCoordinates hJ).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, roundCoordinates_map hJ]
  rw [integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp [div_eq_mul_inv, mul_comm]

theorem ae_uniformCoordinates_mem {n m : ℕ} :
    ∀ᵐ u ∂uniformCoordinatesLaw n m,
      (∀ i j, u.1 i j ∈ Set.Ico 0 1) ∧ (∀ i j, u.2 i j ∈ Set.Ico 0 1) := by
  have hrows (k : ℕ) :
      ∀ᵐ u ∂Measure.pi (fun _ : Fin n => Measure.pi fun _ : Fin k => unitLaw),
        ∀ i j, u i j ∈ Set.Ico 0 1 := by
    rw [ae_all_iff]
    intro i
    have h : ∀ᵐ (v : Fin k → ℝ) ∂Measure.pi (fun _ : Fin k => unitLaw),
        ∀ j, v j ∈ Set.Ico 0 1 := by
      rw [ae_all_iff]
      intro j
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => unitLaw) j).ae
        (ae_restrict_mem (μ := volume) measurableSet_Ico)
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => Measure.pi fun _ : Fin k => unitLaw) i).ae h
  exact (Measure.quasiMeasurePreserving_fst.ae (hrows m)).and
    (Measure.quasiMeasurePreserving_snd.ae (hrows (m+1)))

noncomputable def idealScore {n m : ℕ} (w : Edge n → ℝ) (u : UniformCoordinates n m) : ℝ :=
  best w (gramPhase fun i j => idealRow (u.1 i) (u.2 i) j)

noncomputable def roundedScore {n m J : ℕ} (hJ : 0 < J) (K : ℕ) (w : Edge n → ℝ)
    (u : UniformCoordinates n m) : ℝ :=
  meshBest K w (gramPhase fun i => gridRow ((roundCoordinates hJ u).1 i)
    ((roundCoordinates hJ u).2 i))

theorem integral_roundedScore {n m J : ℕ} (hJ : 0 < J) (K : ℕ) (w : Edge n → ℝ) :
    ∫ u, roundedScore (m := m) hJ K w u ∂uniformCoordinatesLaw n m = quadrature m J K w :=
  integral_roundCoordinates hJ
    (fun g => meshBest K w (gramPhase fun i => gridRow (g.1 i) (g.2 i)))

noncomputable def idealGram {n m : ℕ} (u : UniformCoordinates n m) (e : Edge n) : ℂ :=
  inner ℂ (idealRow (u.1 e.val.2) (u.2 e.val.2)) (idealRow (u.1 e.val.1) (u.2 e.val.1))

noncomputable def idealGramInv {n m : ℕ} (e : Edge n) (u : UniformCoordinates n m) : ℝ :=
  ‖idealGram u e‖⁻¹

/-- All deterministic and finite averaging steps, assuming the inverse moment estimate. -/
theorem ideal_expectation_grid_error {n m J K : ℕ} (hJ : 0 < J) (hK : 0 < K)
    (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hi : Integrable (idealScore (m := m) w) (uniformCoordinatesLaw n m))
    (hz : ∀ᵐ u ∂uniformCoordinatesLaw n m, ∀ e, idealGram u e ≠ 0)
    (hv : ∀ e : Edge n, Integrable (idealGramInv (m := m) e) (uniformCoordinatesLaw n m))
    (hmean : ∀ e : Edge n, ∫ u, idealGramInv e u ∂uniformCoordinatesLaw n m ≤
      2 * Real.sqrt (m+1 : ℕ)) :
    |(∫ u, idealScore w u ∂uniformCoordinatesLaw n m) - quadrature m J K w| ≤
      (∑ e, w e) * (8 * Real.sqrt (m+1 : ℕ) *
        (Real.sqrt (((m+1 : ℕ) : ℝ) / J) + Real.pi / J) + 2 * Real.pi / K) := by
  let μ := uniformCoordinatesLaw n m
  let δ := Real.sqrt (((m+1 : ℕ) : ℝ) / J) + Real.pi / J
  let gap := (∑ e, w e) * (2 * Real.pi / K)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hμ : IsProbabilityMeasure μ := by unfold μ uniformCoordinatesLaw; infer_instance
  have hr : Integrable (roundedScore (m := m) hJ K w) μ := by
    let f : Grids n m J → ℝ := fun g => meshBest K w (gramPhase fun i => gridRow (g.1 i) (g.2 i))
    let _ := Measure.isProbabilityMeasure_map
      (μ := μ) (measurable_roundCoordinates (n := n) (m := m) hJ).aemeasurable
    have hf : Integrable f (μ.map (roundCoordinates hJ)) := Integrable.of_finite
    exact hf.comp_measurable (measurable_roundCoordinates hJ)
  have hb : ∀ᵐ u ∂μ, |idealScore w u - roundedScore hJ K w u| ≤
      (∑ e, (w e * (4 * δ)) * idealGramInv e u) + gap := by
    filter_upwards [ae_uniformCoordinates_mem (n := n) (m := m), hz] with u hu hne
    obtain ⟨hx, hθ⟩ := hu
    have h := ideal_score_grid_error hJ hK w hw u.1 u.2 hx hθ hne
    have ha : (fun i j => binIndex hJ (u.1 i j) (hx i j)) = (roundCoordinates hJ u).1 := by
      funext i j
      exact (roundBin_eq_binIndex hJ _ (hx i j)).symm
    have hb' : (fun i j => binIndex hJ (u.2 i j) (hθ i j)) = (roundCoordinates hJ u).2 := by
      funext i j
      exact (roundBin_eq_binIndex hJ _ (hθ i j)).symm
    dsimp only at h
    simp only [congrFun ha, congrFun hb'] at h
    simpa only [idealScore, roundedScore, idealGramInv, idealGram, δ, gap, div_eq_mul_inv, mul_assoc]
      using h
  have hterm (e : Edge n) :
      Integrable (fun u => (w e * (4 * δ)) * idealGramInv e u) μ :=
    (hv e).const_mul _
  have hs : Integrable (fun u => ∑ e, (w e * (4 * δ)) * idealGramInv e u) μ :=
    integrable_finsetSum _ (fun e _ => hterm e)
  rw [← integral_roundedScore hJ K w, ← integral_sub hi hr]
  calc
    _ ≤ ∫ u, |idealScore w u - roundedScore hJ K w u| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun u => idealScore w u - roundedScore hJ K w u)
    _ ≤ ∫ u, (∑ e, (w e * (4 * δ)) * idealGramInv e u) + gap ∂μ :=
      integral_mono_ae (hi.sub hr).abs (hs.add (integrable_const gap)) hb
    _ = (∑ e, (w e * (4 * δ)) * ∫ u, idealGramInv e u ∂μ) + gap := by
      rw [integral_add hs (integrable_const gap), integral_finsetSum _ (fun e _ => hterm e)]
      simp only [integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ ≤ _ := by
      have hh := sum_le_sum (s := (univ : Finset (Edge n))) (fun e _ =>
        mul_le_mul_of_nonneg_left (hmean e) (mul_nonneg (hw e) (by positivity : 0 ≤ 4 * δ)))
      refine (add_le_add hh le_rfl).trans_eq ?_
      simp_rw [mul_assoc, ← sum_mul]
      unfold gap δ
      ring

end MO492230
