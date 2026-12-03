import Mathlib

open scoped BigOperators
open MeasureTheory Set

namespace A335319

theorem finite_geometric_remainder {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (K : ℕ) :
    let truncated := ∑ j ∈ Finset.range K, ((1 - x) / 2)^j / 2
    0 ≤ 1 / (1 + x) - truncated ∧
      1 / (1 + x) - truncated ≤ (1 / 2 : ℝ)^K := by
  let r := (1 - x) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hr₁ : r ≤ 1 / 2 := by dsimp [r]; linarith
  have hpos : 0 < 1 + x := by linarith
  have hsum : (∑ j ∈ Finset.range K, r^j / 2) * (1 + x) = 1 - r^K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      dsimp [r]
      ring
  change 0 ≤ 1 / (1 + x) - (∑ j ∈ Finset.range K, r^j / 2) ∧ _
  have heq : 1 / (1 + x) - (∑ j ∈ Finset.range K, r^j / 2) =
      r^K / (1 + x) := by
    apply (eq_div_iff hpos.ne').mpr
    rw [sub_mul, hsum, div_mul_cancel₀ _ hpos.ne']
    ring
  rw [heq]
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ hpos).mpr
  calc
    r^K ≤ (1 / 2 : ℝ)^K := pow_le_pow_left₀ hr hr₁ _
    _ ≤ (1 / 2 : ℝ)^K * (1 + x) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]

theorem gamma_moment (s k : ℕ) :
    (∫ t : ℝ in Ioi 0, t^s * Real.exp (-((k + 1 : ℕ) : ℝ) * t)) =
      (s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (s : ℝ) + 1) (r := ((k + 1 : ℕ) : ℝ)) (by positivity) (by positivity)
  have hg : Real.Gamma ((s : ℝ) + 1) = s.factorial := by
    exact_mod_cast Real.Gamma_nat_eq_factorial s
  rw [hg, add_sub_cancel_right] at h
  rw [← Nat.cast_add_one] at h
  simp only [Real.rpow_natCast, one_div, inv_pow] at h
  rw [div_eq_mul_inv, mul_comm (s.factorial : ℝ)]
  simpa only [neg_mul] using h

noncomputable def gammaWeight (s : ℕ) (t : ℝ) : ℝ :=
  t^s * Real.exp (-t)

theorem gammaWeight_integrable (s : ℕ) :
    IntegrableOn (gammaWeight s) (Ioi (0 : ℝ)) := by
  have h := Real.GammaIntegral_convergent (s := (s : ℝ) + 1) (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  change IntegrableOn (fun t : ℝ => t^s * Real.exp (-t)) (Ioi 0)
  simpa only [mul_comm] using h

noncomputable def signedMoment (s k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ)^k * (t^s * Real.exp (-((k + 1 : ℕ) : ℝ) * t))

theorem signedMoment_norm {s k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ‖signedMoment s k t‖ = t^s * Real.exp (-((k + 1 : ℕ) : ℝ) * t) := by
  rw [signedMoment, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity)]

theorem signedMoment_integrable (s k : ℕ) :
    IntegrableOn (signedMoment s k) (Ioi (0 : ℝ)) := by
  refine (gammaWeight_integrable s).mono' (by unfold signedMoment; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [signedMoment_norm ht', gammaWeight]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (pow_nonneg ht' _)
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  nlinarith

theorem signedMoment_tsum (s : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑' k : ℕ, signedMoment s k t) = gammaWeight s t / (1 + Real.exp (-t)) := by
  have hlt : ‖-Real.exp (-t)‖ < 1 := by simp [Real.exp_lt_one_iff, ht]
  have h := (hasSum_geometric_of_norm_lt_one hlt).mul_left (gammaWeight s t)
  convert h.tsum_eq using 1
  · congr 1
    ext k
    unfold signedMoment gammaWeight
    have he : Real.exp (-((k + 1 : ℕ) : ℝ) * t) =
        Real.exp (-t) * Real.exp (-t)^k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [he, show -Real.exp (-t) = (-1) * Real.exp (-t) by ring, mul_pow]
    ring
  · simp [div_eq_mul_inv]

theorem gamma_eta_identity {s : ℕ} (hs : 1 ≤ s) :
    (∫ t : ℝ in Ioi 0, gammaWeight s t / (1 + Real.exp (-t))) =
      (∑' k : ℕ, (-1 : ℝ)^k *
        ((s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1))) := by
  have hnorm (k : ℕ) :
      (∫ t : ℝ in Ioi 0, ‖signedMoment s k t‖) =
        (s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1) := by
    refine (setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
      signedMoment_norm (mem_Ioi.mp ht).le)).trans (gamma_moment s k)
  have hsummable : Summable fun k : ℕ => ∫ t : ℝ in Ioi 0, ‖signedMoment s k t‖ := by
    simp_rw [hnorm, div_eq_mul_inv]
    apply Summable.mul_left
    have hsum : Summable fun k : ℕ => (1 : ℝ) / (k : ℝ)^(s + 1) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    simpa [one_div] using (summable_nat_add_iff 1).mpr hsum
  calc
    _ = ∫ t : ℝ in Ioi 0, ∑' k : ℕ, signedMoment s k t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht =>
        (signedMoment_tsum s (mem_Ioi.mp ht)).symm
    _ = ∑' k : ℕ, ∫ t : ℝ in Ioi 0, signedMoment s k t :=
      (integral_tsum_of_summable_integral_norm (signedMoment_integrable s) hsummable).symm
    _ = _ := by
      apply tsum_congr
      intro k
      unfold signedMoment
      rw [integral_const_mul, gamma_moment]

theorem shifted_alternating_sum {g : ℕ → ℝ} (hg : Summable g) (hzero : g 0 = 0) :
    (∑' k : ℕ, (-1 : ℝ)^k * g (k + 1)) =
      (∑' k : ℕ, g k) - 2 * ∑' k : ℕ, g (2 * k) := by
  let e (k : ℕ) := g (2*k)
  let o (k : ℕ) := g (2*k+1)
  have he : Summable e := hg.comp_injective (by intro a b h; omega)
  have ho : Summable o := hg.comp_injective (by
    intro a b h
    change 2*a+1 = 2*b+1 at h
    omega)
  have he' : Summable fun k : ℕ => e (k+1) := (summable_nat_add_iff 1).mpr he
  have hs : (∑' k : ℕ, e (k+1)) = ∑' k : ℕ, e k := by
    simpa [e, hzero] using he.sum_add_tsum_nat_add 1
  let a (k : ℕ) := (-1 : ℝ)^k * g (k+1)
  have hae (k : ℕ) : a (2*k) = o k := by
    simp [a, o, (show Even (2*k) from ⟨k, by omega⟩).neg_one_pow]
  have hao (k : ℕ) : a (2*k+1) = -e (k+1) := by
    simp [a, e, (show Odd (2*k+1) from ⟨k, by omega⟩).neg_one_pow,
      show 2*k+1+1 = 2*(k+1) by omega]
  have ha := tsum_even_add_odd (f := a) (ho.congr (fun k => (hae k).symm))
    (he'.neg.congr (fun k => (hao k).symm))
  simp_rw [hae, hao] at ha
  rw [tsum_neg, hs] at ha
  have htotal := tsum_even_add_odd he ho
  change (∑' k, e k) + (∑' k, o k) = ∑' k, g k at htotal
  change (∑' k, a k) = (∑' k, g k) - 2 * ∑' k, e k
  linarith

theorem gamma_zeta_identity {s : ℕ} (hs : 1 ≤ s) :
    (∫ t : ℝ in Ioi 0, gammaWeight s t / (1 + Real.exp (-t))) =
      (s.factorial : ℝ) * (1 - 2 / (2 : ℝ)^(s+1)) *
        ∑' k : ℕ, 1 / (k : ℝ)^(s+1) := by
  let g (k : ℕ) : ℝ := ((k : ℝ)^(s+1))⁻¹
  have hg : Summable g := Real.summable_nat_pow_inv.mpr (by omega)
  have hzero : g 0 = 0 := by simp [g]
  have hshift : Summable fun k : ℕ => (-1 : ℝ)^k * g (k+1) := by
    apply Summable.of_norm
    have hnorm (k : ℕ) : ‖(-1 : ℝ)^k * g (k+1)‖ = g (k+1) := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (by dsimp [g]; positivity)]
    simp_rw [hnorm]
    exact (summable_nat_add_iff 1).mpr hg
  rw [gamma_eta_identity hs]
  simp_rw [div_eq_mul_inv, one_mul]
  change (∑' k : ℕ, (-1 : ℝ)^k * ((s.factorial : ℝ) * g (k+1))) = _
  simp_rw [mul_left_comm ((-1 : ℝ)^_)]
  rw [hshift.tsum_mul_left, shifted_alternating_sum hg hzero]
  have he (k : ℕ) : g (2*k) = (1 / (2 : ℝ)^(s+1)) * g k := by
    simp [g, Nat.cast_mul, mul_pow, one_div, mul_comm]
  simp_rw [he]
  rw [hg.tsum_mul_left]
  ring

end A335319
