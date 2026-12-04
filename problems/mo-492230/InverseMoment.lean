import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

namespace MO492230

open MeasureTheory Set
open scoped ENNReal

private theorem inverse_square_integral {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => 1 / t^2) (Ioi r) ∧
      (∫ t in Ioi r, 1 / t^2) = 1 / r := by
  have he (t : ℝ) (ht : t ∈ Ioi r) : t ^ (-2 : ℝ) = 1 / t^2 := by
    rw [Real.rpow_neg (hr.trans ht).le, one_div]
    norm_num
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).congr_fun he measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt (by norm_num) hr]
    norm_num [Real.rpow_neg hr.le, one_div]

/-- A quadratic small-ball bound gives the inverse-moment bound by splitting
the layer-cake integral at the square root of the coefficient. -/
theorem inverse_moment_of_small_ball {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D) {f : X → ℝ} (hf : Measurable f)
    (hsmall : ∀ s : ℝ, 0 ≤ s → μ {x | f x ≤ s} ≤ ENNReal.ofReal (D * s^2)) :
    (∀ᵐ x ∂μ, 0 < f x) ∧ Integrable (fun x => (f x)⁻¹) μ ∧
      (∫ x, (f x)⁻¹ ∂μ) ≤ 2 * Real.sqrt D := by
  let r := Real.sqrt D
  have hr : 0 < r := Real.sqrt_pos.mpr hD
  have hr2 : r^2 = D := Real.sq_sqrt hD.le
  let g := fun x => (f x)⁻¹
  have hm : Measurable g := hf.inv
  have hpos : ∀ᵐ x ∂μ, 0 < f x := by
    rw [ae_iff]
    simpa only [not_lt, zero_pow (by decide : 2 ≠ 0), mul_zero, ENNReal.ofReal_zero,
      le_zero_iff] using hsmall 0 le_rfl
  have hnonneg : 0 ≤ᵐ[μ] g := hpos.mono (fun _ hx => (inv_pos.mpr hx).le)
  have htail (t : ℝ) (ht : 0 < t) :
      μ {x | t < g x} ≤ ENNReal.ofReal (D * (1 / t^2)) := by
    have hu : μ {x | t < g x} ≤ μ {x | f x ≤ t⁻¹} := by
      apply measure_mono_ae
      filter_upwards [hpos] with x hx htg
      exact ((lt_inv_comm₀ ht hx).mp htg).le
    apply hu.trans
    simpa only [inv_pow, one_div] using hsmall t⁻¹ (inv_nonneg.mpr ht.le)
  have hor : Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t r with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact hr.trans ht
  have hhead : (∫⁻ t in Ioc 0 r, μ {x | t < g x}) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ∫⁻ _ in Ioc 0 r, (1 : ℝ≥0∞) := lintegral_mono fun _ => by
        simpa only [measure_univ] using (measure_mono (subset_univ _) : μ _ ≤ μ univ)
      _ = _ := by rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hpow := inverse_square_integral hr
  have hrem : (∫⁻ t in Ioi r, μ {x | t < g x}) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ∫⁻ t in Ioi r, ENNReal.ofReal (D * (1 / t^2)) :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => htail t (hr.trans ht)))
      _ = ENNReal.ofReal (∫ t in Ioi r, D * (1 / t^2)) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal (hpow.1.const_mul D)
          (Filter.Eventually.of_forall (fun t => mul_nonneg hD.le (by positivity)))
      _ = _ := by
        rw [integral_const_mul, hpow.2, ← hr2]
        congr 1
        field_simp
  have hh : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal (2*r) := by
    rw [lintegral_eq_lintegral_meas_lt μ hnonneg hm.aemeasurable, hor,
      lintegral_union measurableSet_Ioi (disjoint_left.mpr fun _ ht hu => not_lt_of_ge ht.2 hu),
      two_mul, ENNReal.ofReal_add hr.le hr.le]
    exact add_le_add hhead hrem
  have hi : Integrable g μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnonneg).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hpos, hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

open ProbabilityTheory

private theorem exp_one_Iic_le (x : ℝ) (hx : 0 ≤ x) :
    expMeasure 1 (Iic x) ≤ ENNReal.ofReal x := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [← Measure.real_def, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, if_pos hx,
    one_mul, ENNReal.toReal_ofReal hx]
  linarith [Real.add_one_le_exp (-x)]

private theorem ae_exp_one_pos : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  rw [ae_iff]
  have hz : expMeasure 1 (Iic 0) = 0 :=
    le_antisymm (by simpa only [ENNReal.ofReal_zero] using exp_one_Iic_le 0 le_rfl) (by positivity)
  simp only [not_lt]
  change expMeasure 1 (Iic 0) = 0
  exact hz

/-- The first coordinate of normalized exponential masses has a quadratic
small-ball bound after taking its square root. Only the mean of the sum
of the other masses is needed. -/
theorem normalized_exp_small_ball {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {D : ℝ} (hD : 1 ≤ D) {T : X → ℝ} (hm : Measurable T)
    (hi : Integrable T μ) (hn : 0 ≤ᵐ[μ] T) (hmean : (∫ x, T x ∂μ) ≤ D - 1)
    (s : ℝ) (hs : 0 ≤ s) :
    (expMeasure 1).prod μ {p | Real.sqrt (p.1 / (p.1 + T p.2)) ≤ s} ≤
      ENNReal.ofReal (D * s^2) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  by_cases hlarge : 1 ≤ D * s^2
  · exact (measure_mono (subset_univ _)).trans (by simpa using ENNReal.ofReal_le_ofReal hlarge)
  have hs2 : s^2 < 1 := by
    have hh := mul_le_mul_of_nonneg_right hD (sq_nonneg s)
    linarith
  let a := s^2 / (1 - s^2)
  have ha : 0 ≤ a := div_nonneg (sq_nonneg s) (sub_nonneg.mpr hs2.le)
  have hind :
      (expMeasure 1).prod μ {p | Real.sqrt (p.1 / (p.1 + T p.2)) ≤ s} ≤
        (expMeasure 1).prod μ {p | p.1 ≤ a * T p.2} := by
    apply measure_mono_ae
    have hp := (Measure.quasiMeasurePreserving_fst (ν := μ)).ae ae_exp_one_pos
    have ht := (Measure.quasiMeasurePreserving_snd (μ := expMeasure 1)).ae hn
    filter_upwards [hp, ht] with p hp ht h
    change 0 < p.1 at hp
    change 0 ≤ T p.2 at ht
    change Real.sqrt (p.1 / (p.1 + T p.2)) ≤ s at h
    have hsum := add_pos_of_pos_of_nonneg hp ht
    have h' := (div_le_iff₀ hsum).mp ((Real.sqrt_le_left hs).mp h)
    change p.1 ≤ a * T p.2
    unfold a
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sub_pos.mpr hs2)).mpr (by nlinarith only [h'])
  refine hind.trans ?_
  have hset : MeasurableSet {p : ℝ × X | p.1 ≤ a * T p.2} := by
    exact measurableSet_le measurable_fst (measurable_const.mul (hm.comp measurable_snd))
  rw [Measure.prod_apply_symm hset]
  change (∫⁻ x, expMeasure 1 (Iic (a * T x)) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (a * T x) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hn] with x hx
      exact exp_one_Iic_le (a * T x) (mul_nonneg ha hx)
    _ = ENNReal.ofReal (a * ∫ x, T x ∂μ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul a)
        (hn.mono fun _ hx => mul_nonneg ha hx), integral_const_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul_of_nonneg_left hmean ha).trans
      unfold a
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sub_pos.mpr hs2)).mpr
      have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hlarge) (sq_nonneg s)
      nlinarith only [hh]

theorem normalized_exp_inverse_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {D : ℝ} (hD : 1 ≤ D) {T : X → ℝ} (hm : Measurable T)
    (hi : Integrable T μ) (hn : 0 ≤ᵐ[μ] T) (hmean : (∫ x, T x ∂μ) ≤ D - 1) :
    let ν := (expMeasure 1).prod μ
    let r := fun p : ℝ × X => Real.sqrt (p.1 / (p.1 + T p.2))
    (∀ᵐ p ∂ν, 0 < r p) ∧ Integrable (fun p => (r p)⁻¹) ν ∧
      (∫ p, (r p)⁻¹ ∂ν) ≤ 2 * Real.sqrt D := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact inverse_moment_of_small_ball _ (zero_lt_one.trans_le hD)
    ((measurable_fst.div (measurable_fst.add (hm.comp measurable_snd))).sqrt)
    (normalized_exp_small_ball μ hD hm hi hn hmean)

private theorem exp_one_moment :
    Integrable (fun x : ℝ => x) (expMeasure 1) ∧ (∫ x, x ∂expMeasure 1) = 1 := by
  have hint : (∫⁻ x, ENNReal.ofReal x ∂expMeasure 1) = 1 := by
    have hp : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal x) := measurable_id.ennreal_ofReal
    rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hp hm]
    calc
      _ = ∫⁻ x, gammaPDF 2 1 x := by
        apply lintegral_congr
        intro x
        change gammaPDF 1 1 x * ENNReal.ofReal x = gammaPDF 2 1 x
        by_cases hx : 0 ≤ x
        · have hg : Real.Gamma 2 = 1 := by
            rw [← one_add_one_eq_two, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
          rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx]
          simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
            mul_one, one_mul, hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        · rw [gammaPDF_of_neg (lt_of_not_ge hx), gammaPDF_of_neg (lt_of_not_ge hx), zero_mul]
      _ = 1 := lintegral_gammaPDF_eq_one (by norm_num) zero_lt_one
  have hn := ae_exp_one_pos.mono (fun _ hx => le_of_lt hx)
  have hi : Integrable (fun x : ℝ => x) (expMeasure 1) :=
    ⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (by simp [hint])⟩
  refine ⟨hi, ?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hi hn
  rw [hint] at he
  have hp := integral_nonneg_of_ae hn
  simpa only [ENNReal.toReal_ofReal hp, ENNReal.toReal_one] using congrArg ENNReal.toReal he

/-- In dimension m+1 the squared first coordinate of normalized exponential
masses is E/(E+T), with T the sum of the other m independent masses. -/
theorem normalized_exp_product_inverse_moment (m : ℕ) :
    let μ := (expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1)
    let r := fun p : ℝ × (Fin m → ℝ) => Real.sqrt (p.1 / (p.1 + ∑ j, p.2 j))
    (∀ᵐ p ∂μ, 0 < r p) ∧ Integrable (fun p => (r p)⁻¹) μ ∧
      (∫ p, (r p)⁻¹ ∂μ) ≤ 2 * Real.sqrt (m+1 : ℕ) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ => expMeasure 1
  let T (v : Fin m → ℝ) := ∑ j, v j
  have hm : Measurable T := Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  have hi (j : Fin m) : Integrable (fun v => v j) μ :=
    (measurePreserving_eval (fun _ : Fin m => expMeasure 1) j).integrable_comp_of_integrable
      exp_one_moment.1
  have hpos : ∀ᵐ v ∂μ, ∀ j, 0 ≤ v j := by
    rw [ae_all_iff]
    intro j
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => expMeasure 1) j).ae
      (ae_exp_one_pos.mono fun _ hx => hx.le)
  have hn : 0 ≤ᵐ[μ] T := hpos.mono fun _ h => Finset.sum_nonneg fun j _ => h j
  have hmean : (∫ v, T v ∂μ) = m := by
    unfold T
    rw [integral_finsetSum _ (fun j _ => hi j)]
    have he (j : Fin m) : (∫ v, v j ∂μ) = 1 := by
      have h := measurePreserving_eval (fun _ : Fin m => expMeasure 1) j
      change (∫ v, (id : ℝ → ℝ) (Function.eval j v) ∂μ) = 1
      rw [← integral_map h.measurable.aemeasurable measurable_id.aestronglyMeasurable, h.map_eq]
      exact exp_one_moment.2
    simp [he]
  apply normalized_exp_inverse_moment μ (D := (m+1 : ℕ)) (by exact_mod_cast Nat.succ_pos m) hm
    (integrable_finsetSum _ (fun j _ => hi j)) hn
  rw [hmean]
  push_cast
  linarith

end MO492230
