import Mathlib
import OMAStatements.S_mo_314793

namespace MO314793

open Finset OMA.S_mo_314793

private def binomialTerm (u : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * u ^ (n - k) * (1 - u) ^ k

private theorem binomialTerm_succ (u : ℝ) {n k : ℕ} (hk : k < n) :
    binomialTerm u (n + 1) (k + 1) =
      (1 - u) * binomialTerm u n k + u * binomialTerm u n (k + 1) := by
  unfold binomialTerm
  rw [Nat.choose_succ_succ', Nat.cast_add,
    show n + 1 - (k + 1) = n - k by omega,
    show n - k = (n - (k + 1)) + 1 by omega, pow_succ (1 - u), pow_succ u]
  ring

private theorem binomialTail_succ (u : ℝ) (a b : ℕ) :
    (∑ k ∈ range (b + 2), binomialTerm u (a + (b + 1) + 1) k) =
      (∑ k ∈ range (b + 1), binomialTerm u (a + b + 1) k) +
        ((a + b + 1).choose (b + 1) : ℝ) * u ^ (a + 1) * (1 - u) ^ (b + 1) := by
  let n := a + b + 1
  have hn : a + (b + 1) + 1 = n + 1 := by dsimp [n]; omega
  have hnb : n - (b + 1) = a := by dsimp [n]; omega
  rw [hn]
  calc
    _ = binomialTerm u (n + 1) 0 +
        ∑ k ∈ range (b + 1), binomialTerm u (n + 1) (k + 1) := by
      rw [sum_range_succ', add_comm]
    _ = u * binomialTerm u n 0 +
        ∑ k ∈ range (b + 1), ((1 - u) * binomialTerm u n k + u * binomialTerm u n (k + 1)) := by
      congr 1
      · simp [binomialTerm, pow_succ, mul_comm]
      · apply sum_congr rfl
        intro k hk
        exact binomialTerm_succ u (by dsimp [n]; exact (mem_range.mp hk).trans_le (by omega))
    _ = (1 - u) * (∑ k ∈ range (b + 1), binomialTerm u n k) +
        u * (∑ k ∈ range (b + 2), binomialTerm u n k) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_succ' (binomialTerm u n) (b + 1)]
      ring
    _ = _ := by
      rw [sum_range_succ (binomialTerm u n) (b + 1), binomialTerm, hnb, pow_succ u]
      ring

private theorem binomialTail_eq_waitingSum (u : ℝ) (a b : ℕ) :
    (∑ k ∈ range (b + 1), binomialTerm u (a + b + 1) k) =
      ∑ k ∈ range (b + 1), ((a + k).choose k : ℝ) * u ^ (a + 1) * (1 - u) ^ k := by
  induction b with
  | zero => simp [binomialTerm]
  | succ b ih =>
    rw [binomialTail_succ, ih, sum_range_succ _ (b + 1), Nat.add_assoc]

theorem winsGivenCounts_eq_waitingSum (u : ℝ) (i j : ℕ) :
    winsGivenCounts u i j =
      ∑ k ∈ range (2 * j + 1), ((2 * i + k).choose k : ℝ) * u ^ (2 * i + 1) * (1 - u) ^ k := by
  unfold winsGivenCounts
  calc
    _ = ∑ k ∈ range (2 * j + 1), binomialTerm u (2 * i + 2 * j + 1) k := by
      rw [← sum_range_reflect (binomialTerm u (2 * i + 2 * j + 1)) (2 * j + 1)]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      unfold binomialTerm
      rw [show 2 * j + 1 - 1 - k = 2 * j - k by omega,
        show 2 * i + 2 * j + 1 - (2 * j - k) = 2 * i + 1 + k by omega,
        ← Nat.choose_symm (show 2 * i + 1 + k ≤ 2 * i + 2 * j + 1 by omega),
        show 2 * i + 2 * j + 1 - (2 * i + 1 + k) = 2 * j - k by omega]
    _ = _ := binomialTail_eq_waitingSum u (2 * i) (2 * j)

open Real MeasureTheory Set

noncomputable def erlangDensity (a : ℕ) (v t : ℝ) : ℝ :=
  v ^ (a + 1) / (a.factorial : ℝ) * (t ^ a * exp (-(v * t)))

noncomputable def erlangTail (b : ℕ) (t : ℝ) : ℝ :=
  exp (-t) * ∑ k ∈ range (b + 1), t ^ k / (k.factorial : ℝ)

theorem integrableOn_pow_exp_neg_mul (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ n * exp (-(r * t))) (Ioi 0) := by
  simpa only [rpow_natCast, rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one hr

theorem integral_pow_exp_neg_mul (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), t ^ n * exp (-(r * t))) = (n.factorial : ℝ) / r ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hr
  simp only [add_sub_cancel_right, rpow_natCast] at h
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by simp, rpow_natCast] at h
  rw [Nat.cast_succ, Gamma_nat_eq_factorial, div_pow, one_pow, div_mul_eq_mul_div, one_mul] at h
  exact h

theorem integral_erlangDensity_exp {v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) (a : ℕ) :
    (∫ t in Ioi (0 : ℝ), erlangDensity a v t * exp (-(s * t))) =
      (v / (v + s)) ^ (a + 1) := by
  have hvs : 0 < v + s := by linarith
  have hf : (a.factorial : ℝ) ≠ 0 := by positivity
  calc
    _ = ∫ t in Ioi (0 : ℝ), (v ^ (a + 1) / (a.factorial : ℝ)) *
          (t ^ a * exp (-((v + s) * t))) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [erlangDensity, show -((v + s) * t) = -(v * t) + -(s * t) by ring, exp_add]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_pow_exp_neg_mul _ hvs, div_pow]
      field_simp [hf, hvs.ne']

theorem integral_erlangDensity {v : ℝ} (hv : 0 < v) (a : ℕ) :
    (∫ t in Ioi (0 : ℝ), erlangDensity a v t) = 1 := by
  simpa [hv.ne'] using integral_erlangDensity_exp hv (le_refl (0 : ℝ)) a

theorem erlangDensity_scale (a : ℕ) (v t : ℝ) :
    erlangDensity a v t = v * erlangDensity a 1 (v * t) := by
  simp only [erlangDensity, one_pow, one_mul, mul_pow, pow_succ v]
  ring

private theorem erlangTail_succ (b : ℕ) (t : ℝ) :
    erlangTail (b + 1) t = erlangTail b t + erlangDensity (b + 1) 1 t := by
  simp only [erlangTail, sum_range_succ _ (b + 1), mul_add, erlangDensity, one_pow, one_mul]
  ring

theorem hasDerivAt_erlangTail (b : ℕ) (t : ℝ) :
    HasDerivAt (erlangTail b) (-erlangDensity b 1 t) t := by
  induction b with
  | zero =>
    have hfun : erlangTail 0 = fun x => exp (-x) := by
      funext x
      simp [erlangTail]
    simpa [hfun, erlangDensity] using ((hasDerivAt_id t).neg.exp)
  | succ b ih =>
    have hpow : HasDerivAt (fun x : ℝ => x ^ (b + 1)) ((b + 1 : ℝ) * t ^ b) t := by
      simpa using (hasDerivAt_pow (b + 1) t)
    have hexp : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp)
    have h := ih.add ((hpow.mul hexp).const_mul (1 / ((b + 1).factorial : ℝ)))
    have hfun : erlangTail (b + 1) = erlangTail b +
        fun x => 1 / ((b + 1).factorial : ℝ) * (x ^ (b + 1) * exp (-x)) := by
      funext x
      rw [erlangTail_succ]
      simp [erlangDensity]
    rw [hfun]
    convert h using 1 <;> try rfl
    simp only [erlangDensity, one_pow, one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hfac : (b.factorial : ℝ) ≠ 0 := by positivity
    have hb : (b : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hb]
    ring

open Filter
open scoped Topology

private theorem tendsto_erlangTail (b : ℕ) :
    Tendsto (erlangTail b) atTop (𝓝 0) := by
  induction b with
  | zero =>
    apply (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).congr
    intro x
    simp [erlangTail]
  | succ b ih =>
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (b + 1)).const_mul
      (1 / ((b + 1).factorial : ℝ))
    have hh := ih.add h
    rw [mul_zero, add_zero] at hh
    apply hh.congr
    intro x
    simp [erlangTail_succ, erlangDensity]

theorem erlangTail_eq_integral (b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    erlangTail b t = ∫ x in Ioi t, erlangDensity b 1 x := by
  have hi : IntegrableOn (erlangDensity b 1) (Ioi (0 : ℝ)) := by
    have heq : erlangDensity b 1 = fun x =>
        (1 / (b.factorial : ℝ)) * (x ^ b * exp (-(1 * x))) := by
      funext x
      simp only [erlangDensity, one_pow]
    rw [heq]
    exact (integrableOn_pow_exp_neg_mul b zero_lt_one).const_mul _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x (_ : x ∈ Ici t) => hasDerivAt_erlangTail b x)
    (hi.neg.mono_set (Ioi_subset_Ioi ht)) (tendsto_erlangTail b)
  rw [integral_neg, zero_sub, neg_inj] at h
  exact h.symm

private theorem erlangProductTerm (a k : ℕ) {v : ℝ} (hv : 0 < v) :
    (∫ t in Ioi (0 : ℝ), (v ^ (a + 1) / ((a.factorial : ℝ) * (k.factorial : ℝ))) *
        (t ^ (a + k) * exp (-((v + 1) * t)))) =
      ((a + k).choose k : ℝ) * (v / (1 + v)) ^ (a + 1) * (1 - v / (1 + v)) ^ k := by
  have hv1 : 0 < v + 1 := by positivity
  have hc : ((a + k).choose k : ℝ) * (a.factorial : ℝ) * (k.factorial : ℝ) =
      ((a + k).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a k
  rw [integral_const_mul, integral_pow_exp_neg_mul _ hv1, ← hc]
  rw [show 1 + v = v + 1 by ring, show 1 - v / (v + 1) = 1 / (v + 1) by
    field_simp [hv1.ne']; ring]
  rw [div_pow, div_pow, one_pow, show a + k + 1 = (a + 1) + k by omega, pow_add]
  field_simp [hv1.ne', show (a.factorial : ℝ) ≠ 0 by positivity,
    show (k.factorial : ℝ) ≠ 0 by positivity]
  ring

theorem winsGivenCounts_eq_integral {v : ℝ} (hv : 0 < v) (i j : ℕ) :
    winsGivenCounts (v / (1 + v)) i j =
      ∫ t in Ioi (0 : ℝ), erlangDensity (2 * i) v t * erlangTail (2 * j) t := by
  rw [winsGivenCounts_eq_waitingSum]
  simp_rw [← erlangProductTerm (2 * i) _ hv]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with t
    unfold erlangDensity erlangTail
    rw [← mul_assoc, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [pow_add, show -((v + 1) * t) = -(v * t) + -t by ring, exp_add]
    ring
  · intro k _
    exact (integrableOn_pow_exp_neg_mul (2 * i + k) (by positivity : 0 < v + 1)).const_mul _

end MO314793
