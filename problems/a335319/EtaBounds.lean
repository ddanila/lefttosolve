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

noncomputable def etaPolynomial (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range K, ((1 - x) / 2)^j / 2

theorem etaPolynomial_bounds {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (K : ℕ) :
    0 ≤ etaPolynomial K x ∧ etaPolynomial K x ≤ 1 / (1 + x) ∧
      1 / (1 + x) ≤ etaPolynomial K x + (1 / 2 : ℝ)^K := by
  obtain ⟨hl, hu⟩ := finite_geometric_remainder hx hx₁ K
  change 0 ≤ 1 / (1 + x) - etaPolynomial K x at hl
  change 1 / (1 + x) - etaPolynomial K x ≤ (1 / 2 : ℝ)^K at hu
  refine ⟨?_, by linarith, by linarith⟩
  unfold etaPolynomial
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem gammaWeight_nonneg (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gammaWeight s t :=
  mul_nonneg (pow_nonneg ht _) (Real.exp_pos _).le

theorem weighted_integrable (s : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ 1) :
    IntegrableOn (fun t => gammaWeight s t * f t) (Ioi (0 : ℝ)) := by
  refine (gammaWeight_integrable s).mono' (by unfold gammaWeight; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hw := gammaWeight_nonneg s (mem_Ioi.mp ht).le
  rw [norm_mul, Real.norm_of_nonneg hw]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb t (mem_Ioi.mp ht)) hw

theorem eta_integral_enclosure (s K : ℕ) :
    let low := ∫ t : ℝ in Ioi 0, gammaWeight s t * etaPolynomial K (Real.exp (-t))
    let value := ∫ t : ℝ in Ioi 0, gammaWeight s t / (1 + Real.exp (-t))
    low ≤ value ∧ value ≤ low + (s.factorial : ℝ) * (1 / 2 : ℝ)^K := by
  let f (t : ℝ) := etaPolynomial K (Real.exp (-t))
  let g (t : ℝ) := 1 / (1 + Real.exp (-t))
  have hg (t : ℝ) : 0 ≤ g t ∧ g t ≤ 1 := by
    refine ⟨by dsimp [g]; positivity, ?_⟩
    dsimp [g]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (-t)])
  have hf (t : ℝ) (ht : 0 < t) :
      0 ≤ f t ∧ f t ≤ g t ∧ g t ≤ f t + (1 / 2 : ℝ)^K :=
    etaPolynomial_bounds (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)) K
  have hfi := weighted_integrable s (f := f) (by unfold f etaPolynomial; fun_prop)
    (fun t ht => by rw [Real.norm_of_nonneg (hf t ht).1]; exact (hf t ht).2.1.trans (hg t).2)
  have hgi := weighted_integrable s (f := g) (by
    unfold g
    apply continuous_const.div (by fun_prop)
    intro t
    positivity) (fun t _ => by rw [Real.norm_of_nonneg (hg t).1]; exact (hg t).2)
  have hconstant : IntegrableOn (fun t => (1 / 2 : ℝ)^K * gammaWeight s t) (Ioi (0 : ℝ)) :=
    (gammaWeight_integrable s).const_mul _
  have hsum : (∫ t : ℝ in Ioi 0, gammaWeight s t) = s.factorial := by
    unfold gammaWeight
    simpa using gamma_moment s 0
  have hlow : (∫ t : ℝ in Ioi 0, gammaWeight s t * f t) ≤
      ∫ t : ℝ in Ioi 0, gammaWeight s t * g t := by
    apply setIntegral_mono_on hfi hgi measurableSet_Ioi
    intro t ht
    exact mul_le_mul_of_nonneg_left (hf t (mem_Ioi.mp ht)).2.1
      (gammaWeight_nonneg s (mem_Ioi.mp ht).le)
  have hhigh : (∫ t : ℝ in Ioi 0, gammaWeight s t * g t) ≤
      ∫ t : ℝ in Ioi 0, (gammaWeight s t * f t + (1 / 2 : ℝ)^K * gammaWeight s t) := by
    apply setIntegral_mono_on hgi (hfi.add hconstant) measurableSet_Ioi
    intro t ht
    have h := mul_le_mul_of_nonneg_left (hf t (mem_Ioi.mp ht)).2.2
      (gammaWeight_nonneg s (mem_Ioi.mp ht).le)
    change gammaWeight s t * g t ≤
      gammaWeight s t * f t + (1 / 2 : ℝ)^K * gammaWeight s t
    linarith only [h, mul_add (gammaWeight s t) (f t) ((1 / 2 : ℝ)^K)]
  rw [integral_add hfi hconstant, integral_const_mul, hsum, mul_comm ((1 / 2 : ℝ)^K)] at hhigh
  simpa only [f, g, one_div, div_eq_mul_inv, one_mul] using And.intro hlow hhigh

noncomputable def etaCoefficient (j k : ℕ) : ℝ :=
  (-1 : ℝ)^k * (j.choose k : ℝ) / 2^(j+1)

theorem etaPolynomial_expand (K : ℕ) (x : ℝ) :
    etaPolynomial K x =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (j+1), etaCoefficient j k * x^k := by
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow, div_div, ← pow_succ, show 1 - x = -x + 1 by ring, add_pow,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [show -x = (-1)*x by ring, mul_pow, one_pow]
  unfold etaCoefficient
  ring

theorem gamma_exp_pow_integrable (s k : ℕ) :
    IntegrableOn (fun t => gammaWeight s t * Real.exp (-t)^k) (Ioi (0 : ℝ)) := by
  apply weighted_integrable s (by fun_prop)
  intro t ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

theorem gamma_exp_pow_integral (s k : ℕ) :
    (∫ t : ℝ in Ioi 0, gammaWeight s t * Real.exp (-t)^k) =
      (s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1) := by
  refine (setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)).trans (gamma_moment s k)
  unfold gammaWeight
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem eta_integral_eq_finite_sum (s K : ℕ) :
    (∫ t : ℝ in Ioi 0, gammaWeight s t * etaPolynomial K (Real.exp (-t))) =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (j+1),
        etaCoefficient j k * ((s.factorial : ℝ) / ((k + 1 : ℕ) : ℝ)^(s + 1)) := by
  have hi (j k : ℕ) : IntegrableOn (fun t => etaCoefficient j k *
      (gammaWeight s t * Real.exp (-t)^k)) (Ioi (0 : ℝ)) :=
    (gamma_exp_pow_integrable s k).const_mul _
  calc
    _ = ∫ t : ℝ in Ioi 0, ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (j+1),
          etaCoefficient j k * (gammaWeight s t * Real.exp (-t)^k) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp_rw [etaPolynomial_expand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun k _ => hi j k)]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_const_mul, gamma_exp_pow_integral]

noncomputable def etaTruncation (s K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (j+1),
    etaCoefficient j k / ((k + 1 : ℕ) : ℝ)^s

theorem zeta_enclosure {s : ℕ} (hs : 2 ≤ s) (K : ℕ) :
    let scale : ℝ := 1 - 2 / (2 : ℝ)^s
    let low := etaTruncation s K
    low / scale ≤ (∑' k : ℕ, 1 / (k : ℝ)^s) ∧
      (∑' k : ℕ, 1 / (k : ℝ)^s) ≤ (low + (1 / 2 : ℝ)^K) / scale := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s-1, by omega⟩
  let z : ℝ := ∑' k : ℕ, 1 / (k : ℝ)^(r+1)
  let c : ℝ := 1 - 2 / (2 : ℝ)^(r+1)
  have hc : 0 < c := by
    dsimp [c]
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    calc
      (2 : ℝ) < 2 ^ (2 : ℕ) := by norm_num
      _ ≤ 2 ^ (r+1) := pow_le_pow_right₀ (by norm_num) hs
  have h := eta_integral_enclosure r K
  dsimp only at h
  have hfinite : (∫ t : ℝ in Ioi 0, gammaWeight r t * etaPolynomial K (Real.exp (-t))) =
      (r.factorial : ℝ) * etaTruncation (r+1) K := by
    rw [eta_integral_eq_finite_sum, etaTruncation]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hfinite, gamma_zeta_identity (by omega : 1 ≤ r)] at h
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  change etaTruncation (r+1) K / c ≤ z ∧ z ≤ (etaTruncation (r+1) K + _) / c
  constructor
  · apply (div_le_iff₀ hc).mpr
    apply le_of_mul_le_mul_left _ hf
    change (r.factorial : ℝ) * etaTruncation (r+1) K ≤ (r.factorial : ℝ) * (z * c)
    rw [mul_comm z c]
    simpa [z, c, mul_assoc, mul_left_comm] using h.1
  · apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_left _ hf
    change (r.factorial : ℝ) * (z * c) ≤
      (r.factorial : ℝ) * (etaTruncation (r+1) K + (1 / 2 : ℝ)^K)
    rw [mul_comm z c]
    simpa [z, c, mul_add, mul_assoc, mul_left_comm] using h.2

def fastChoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

def etaTruncationRat (s K : ℕ) : ℚ :=
  ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (j+1),
    (-1 : ℚ)^k * (fastChoose j k : ℚ) / 2^(j+1) / ((k + 1 : ℕ) : ℚ)^s

theorem etaTruncationRat_cast (s K : ℕ) :
    (etaTruncationRat s K : ℝ) = etaTruncation s K := by
  simp only [etaTruncationRat, etaTruncation, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k hk
  have hkj := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [etaCoefficient, fastChoose, if_pos hkj, ← Nat.choose_eq_factorial_div_factorial hkj]

def zetaLower (s K : ℕ) : ℚ :=
  etaTruncationRat s K / (1 - 2 / (2 : ℚ)^s)

def zetaUpper (s K : ℕ) : ℚ :=
  (etaTruncationRat s K + (1 / 2 : ℚ)^K) / (1 - 2 / (2 : ℚ)^s)

theorem zeta_rat_enclosure {s : ℕ} (hs : 2 ≤ s) (K : ℕ) :
    (zetaLower s K : ℝ) ≤ (∑' k : ℕ, 1 / (k : ℝ)^s) ∧
      (∑' k : ℕ, 1 / (k : ℝ)^s) ≤ (zetaUpper s K : ℝ) := by
  simpa only [zetaLower, zetaUpper, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
    Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, etaTruncationRat_cast] using zeta_enclosure hs K

def poweredLower {R : Type*} [DivInvMonoid R] (l u : R) (n : ℤ) : R :=
  (if 0 ≤ n then l else u)^n

def poweredUpper {R : Type*} [DivInvMonoid R] (l u : R) (n : ℤ) : R :=
  (if 0 ≤ n then u else l)^n

theorem powered_interval {l x u : ℝ} (hl : 0 < l) (hlx : l ≤ x) (hxu : x ≤ u) (n : ℤ) :
    0 ≤ poweredLower l u n ∧ poweredLower l u n ≤ x^n ∧ x^n ≤ poweredUpper l u n := by
  have hx : 0 < x := hl.trans_le hlx
  have hu : 0 < u := hx.trans_le hxu
  by_cases hn : 0 ≤ n
  · simp only [poweredLower, poweredUpper, if_pos hn]
    exact ⟨by positivity, zpow_le_zpow_left₀ hn hl.le hlx,
      zpow_le_zpow_left₀ hn hx.le hxu⟩
  · simp only [poweredLower, poweredUpper, if_neg hn]
    have hneg : 0 ≤ -n := by omega
    refine ⟨by positivity, ?_, ?_⟩
    · have h := zpow_le_zpow_left₀ hneg hx.le hxu
      have hi := inv_anti₀ (zpow_pos hx _) h
      simpa only [zpow_neg, inv_inv] using hi
    · have h := zpow_le_zpow_left₀ hneg hl.le hlx
      have hi := inv_anti₀ (zpow_pos hl _) h
      simpa only [zpow_neg, inv_inv] using hi

theorem powered_product_interval {ι : Type*} (S : Finset ι) (l x u : ι → ℝ)
    (n : ι → ℤ) (hl : ∀ i ∈ S, 0 < l i) (hlx : ∀ i ∈ S, l i ≤ x i)
    (hxu : ∀ i ∈ S, x i ≤ u i) :
    (∏ i ∈ S, poweredLower (l i) (u i) (n i)) ≤ (∏ i ∈ S, x i ^ n i) ∧
    (∏ i ∈ S, x i ^ n i) ≤ (∏ i ∈ S, poweredUpper (l i) (u i) (n i)) := by
  have h i hi := powered_interval (hl i hi) (hlx i hi) (hxu i hi) (n i)
  refine ⟨Finset.prod_le_prod (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1),
    Finset.prod_le_prod ?_ (fun i hi => (h i hi).2.2)⟩
  intro i hi
  exact (h i hi).1.trans (h i hi).2.1

def etaWeight (K k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, 2^(K-(j+1)) * fastChoose j k

theorem etaTruncationRat_grouped (s K : ℕ) :
    etaTruncationRat s K =
      ∑ k ∈ Finset.range K,
        (-1 : ℚ)^k * (etaWeight K k : ℚ) / (2^K * ((k + 1 : ℕ) : ℚ)^s) := by
  unfold etaTruncationRat
  calc
    _ = ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (-1 : ℚ)^k * (fastChoose j k : ℚ) / 2^(j+1) / ((k + 1 : ℕ) : ℚ)^s := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_subset
      · exact Finset.range_mono (Finset.mem_range.mp hj)
      · intro k _ hkj
        have hn : ¬ k ≤ j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hkj
        simp [fastChoose, hn]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp only [etaWeight, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hpow : (2 : ℚ)^K = 2^(K-(j+1))*2^(j+1) := by
        rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hj)]
      rw [hpow]
      have h2 : (2 : ℚ)^(K-(j+1)) ≠ 0 := by positivity
      have hk : (((k + 1 : ℕ) : ℚ)^s) ≠ 0 := by positivity
      field_simp

theorem fastChoose_eq_choose (n k : ℕ) : fastChoose n k = n.choose k := by
  by_cases hk : k ≤ n
  · rw [fastChoose, if_pos hk, Nat.choose_eq_factorial_div_factorial hk]
  · rw [fastChoose, if_neg hk, Nat.choose_eq_zero_of_lt (by omega)]

theorem etaWeight_succ (K k : ℕ) :
    etaWeight (K+1) k = 2 * etaWeight K k + K.choose k := by
  unfold etaWeight
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul, fastChoose_eq_choose]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have he : K + 1 - (j + 1) = (K - (j + 1)) + 1 := by
    have := Finset.mem_range.mp hj
    omega
  rw [he, pow_succ]
  ring

theorem choose_prefix_succ (K k : ℕ) :
    (∑ i ∈ Finset.range (k+1), (K+1).choose i) + K.choose k =
      2 * ∑ i ∈ Finset.range (k+1), K.choose i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (f := fun i => (K+1).choose i) (n := k+1),
      Finset.sum_range_succ (f := fun i => K.choose i) (n := k+1), Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega

theorem etaWeight_add_prefix (K k : ℕ) :
    etaWeight K k + (∑ i ∈ Finset.range (k+1), K.choose i) = 2^K := by
  induction K with
  | zero =>
    simp only [etaWeight, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simpa only [Nat.choose_zero_succ, add_zero] using ih
  | succ K ih =>
    rw [etaWeight_succ, pow_succ]
    have h := choose_prefix_succ K k
    omega

theorem etaWeight_eq_sub_prefix (K k : ℕ) :
    etaWeight K k = 2^K - ∑ i ∈ Finset.range (k+1), fastChoose K i := by
  simp_rw [fastChoose_eq_choose]
  have h := etaWeight_add_prefix K k
  omega

def roundedEtaTerm (s scale k weight : ℕ) : ℤ :=
  ((-1 : ℤ)^k * (weight : ℤ) * (scale : ℤ)) / ((k + 1 : ℤ)^s)

def roundedEtaAcc (s K scale : ℕ) : ℕ → ℕ × ℤ
  | 0 => (2^K, 0)
  | k+1 =>
    let previous := roundedEtaAcc s K scale k
    let weight := previous.1 - fastChoose K k
    (weight, previous.2 + roundedEtaTerm s scale k weight)

theorem roundedEtaAcc_spec (s K scale k : ℕ) :
    roundedEtaAcc s K scale k =
      (2^K - ∑ i ∈ Finset.range k, fastChoose K i,
        ∑ i ∈ Finset.range k, roundedEtaTerm s scale i (etaWeight K i)) := by
  induction k with
  | zero => simp [roundedEtaAcc]
  | succ k ih =>
    rw [roundedEtaAcc, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      ← Nat.sub_add_eq, ← Finset.sum_range_succ, ← etaWeight_eq_sub_prefix]

theorem roundedEtaTerm_bounds (s scale k weight : ℕ) :
    let exactTerm := ((-1 : ℚ)^k * (weight : ℚ) * (scale : ℚ)) / ((k + 1 : ℚ)^s)
    (roundedEtaTerm s scale k weight : ℚ) ≤ exactTerm ∧
      exactTerm ≤ (roundedEtaTerm s scale k weight : ℚ) + 1 := by
  dsimp only
  let a : ℤ := (-1 : ℤ)^k * (weight : ℤ) * (scale : ℤ)
  let b : ℤ := (k + 1 : ℤ)^s
  have hb : 0 < b := by dsimp [b]; positivity
  have hcast : ((-1 : ℚ)^k * (weight : ℚ) * (scale : ℚ)) / ((k + 1 : ℚ)^s) =
      (a : ℚ) / (b : ℚ) := by simp [a, b]
  rw [hcast]
  change ((a / b : ℤ) : ℚ) ≤ (a : ℚ) / (b : ℚ) ∧ _
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hbq).mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · change (a : ℚ) / (b : ℚ) ≤ ((a / b : ℤ) : ℚ) + 1
    apply (div_le_iff₀ hbq).mpr
    have h := Int.emod_add_mul_ediv a b
    have hm := Int.emod_lt_of_pos a hb
    have hi : a ≤ ((a / b) + 1) * b := by
      rw [add_mul, one_mul, mul_comm (a / b) b]
      omega
    exact_mod_cast hi

theorem roundedEta_bounds (s K scale : ℕ) (hscale : 0 < scale) :
    let den : ℚ := (scale : ℚ) * 2^K
    let low : ℚ := ((roundedEtaAcc s K scale K).2 : ℚ)
    low / den ≤ etaTruncationRat s K ∧
      etaTruncationRat s K ≤ (low + K) / den := by
  dsimp only
  rw [roundedEtaAcc_spec, etaTruncationRat_grouped]
  simp only [Int.cast_sum]
  have hden : 0 < (scale : ℚ) * 2^K := by positivity
  have hsum : (∑ k ∈ Finset.range K, (-1 : ℚ)^k * (etaWeight K k : ℚ) /
          (2^K * ((k + 1 : ℕ) : ℚ)^s)) * ((scale : ℚ) * 2^K) =
        ∑ k ∈ Finset.range K,
          (-1 : ℚ)^k * (etaWeight K k : ℚ) * (scale : ℚ) / ((k + 1 : ℚ)^s) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    have htwo : (2 : ℚ)^K ≠ 0 := by positivity
    have hk : ((k + 1 : ℚ)^s) ≠ 0 := by positivity
    field_simp
  constructor
  · rw [div_le_iff₀ hden, hsum]
    exact Finset.sum_le_sum fun k _ => (roundedEtaTerm_bounds s scale k (etaWeight K k)).1
  · rw [le_div_iff₀ hden, hsum]
    have h := Finset.sum_le_sum (s := Finset.range K) fun k _ =>
      (roundedEtaTerm_bounds s scale k (etaWeight K k)).2
    simpa [Finset.sum_add_distrib] using h

def roundedEtaFast (s K scale : ℕ) : ℕ → ℕ × ℕ × ℤ
  | 0 => (1, 2^K, 0)
  | k+1 =>
    let previous := roundedEtaFast s K scale k
    let weight := previous.2.1 - previous.1
    (previous.1 * (K-k) / (k+1), weight,
      previous.2.2 + roundedEtaTerm s scale k weight)

theorem roundedEtaFast_spec (s K scale k : ℕ) :
    roundedEtaFast s K scale k = (K.choose k, roundedEtaAcc s K scale k) := by
  induction k with
  | zero => simp [roundedEtaFast, roundedEtaAcc]
  | succ k ih =>
    rw [roundedEtaFast, ih, roundedEtaAcc, fastChoose_eq_choose,
      ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

def zetaRoundedLower (s K scale : ℕ) : ℚ :=
    ((roundedEtaFast s K scale K).2.2 : ℚ) /
      ((scale : ℚ) * 2^K * (1 - 2 / (2 : ℚ)^s))

def zetaRoundedUpper (s K scale : ℕ) : ℚ :=
    (((roundedEtaFast s K scale K).2.2 : ℚ) + K + scale) /
      ((scale : ℚ) * 2^K * (1 - 2 / (2 : ℚ)^s))

theorem zeta_rounded_enclosure {s : ℕ} (hs : 2 ≤ s) (K : ℕ)
    {scale : ℕ} (hscale : 0 < scale) :
    (zetaRoundedLower s K scale : ℝ) ≤ (∑' k : ℕ, 1 / (k : ℝ)^s) ∧
      (∑' k : ℕ, 1 / (k : ℝ)^s) ≤ (zetaRoundedUpper s K scale : ℝ) := by
  let c : ℚ := 1 - 2 / (2 : ℚ)^s
  have hc : 0 < c := by
    dsimp [c]
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    calc
      (2 : ℚ) < 2 ^ (2 : ℕ) := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  obtain ⟨hl, hu⟩ := roundedEta_bounds s K scale hscale
  have hlo : zetaRoundedLower s K scale ≤ zetaLower s K := by
    unfold zetaRoundedLower zetaLower
    rw [roundedEtaFast_spec, ← div_div]
    exact div_le_div_of_nonneg_right hl hc.le
  have hhi : zetaUpper s K ≤ zetaRoundedUpper s K scale := by
    unfold zetaUpper zetaRoundedUpper
    rw [roundedEtaFast_spec, ← div_div]
    apply div_le_div_of_nonneg_right _ hc.le
    have hex : (1 / 2 : ℚ)^K = scale / ((scale : ℚ) * 2^K) := by
      have hh : (scale : ℚ) ≠ 0 := by positivity
      have htwo : (2 : ℚ)^K ≠ 0 := by positivity
      rw [div_pow, one_pow]
      field_simp
    rw [hex, add_div]
    exact add_le_add hu le_rfl
  obtain ⟨ha, hb⟩ := zeta_rat_enclosure hs K
  exact ⟨(by exact_mod_cast hlo : (zetaRoundedLower s K scale : ℝ) ≤ zetaLower s K).trans ha,
    hb.trans (by exact_mod_cast hhi)⟩

end A335319
