import Gaps
import ContinuedFraction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Multiplicity

namespace A272615Reduction

/-- The factor 3^C is at most three times the binary exponent difference. -/
theorem lowest_ternary_power_le (a A d g h C : ℕ)
    (hd : 0 < d) (hda : d ≤ a) (hg : g ≤ h) (hA : A = C + h)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) : (3 : ℕ)^C ≤ 3 * d := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have dvd := three_pow_dvd_binary_gap a A d g h C hda hg hA equation
  have power4 : (4 : ℕ)^d = (2^d)^2 := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm 2 d]
  have enlarged : (3 : ℕ)^C ∣ 4^d - 1 := by
    rw [power4]
    have factor : ((2 : ℕ)^d)^2 - 1 = (2^d + 1) * (2^d - 1) := by
      simpa using Nat.pow_two_sub_pow_two ((2 : ℕ)^d) 1
    rw [factor]
    exact dvd_mul_of_dvd_right dvd _
  have hn : (4 : ℕ)^d - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hd.ne')
  have upper := (padicValNat_dvd_iff_le hn).mp enlarged
  have lte := padicValNat.pow_sub_pow (p := 3) (by decide : Odd (3 : ℕ))
    (by decide : (1 : ℕ) < 4) (by decide : 3 ∣ 4 - 1) (by decide : ¬ 3 ∣ 4) hd.ne'
  rw [one_pow, show (4 : ℕ) - 1 = 3 by decide, padicValNat_self] at lte
  have hc : C ≤ 1 + padicValNat 3 d := upper.trans_eq lte
  calc
    _ ≤ (3 : ℕ)^(1 + padicValNat 3 d) := Nat.pow_le_pow_right (by decide) hc
    _ = 3 * 3^(padicValNat 3 d) := by rw [pow_add, pow_one]
    _ ≤ _ := Nat.mul_le_mul_left 3 (Nat.le_of_dvd hd pow_padicValNat_dvd)

private theorem exponent_log_bound (a A d g h : ℕ) (hd : 0 < d)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) :
    (a : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log 3 + Real.log 4 := by
  have lg2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have dreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have inv : 1 / (2 : ℝ)^d ≤ 1 / 2 := by
    have le := inverse_power_le_gap (base := 2) (by norm_num) d
      (show Real.log 2 ≤ d * Real.log 2 from le_mul_of_one_le_left lg2 dreal)
    rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at le
  have ratio := dominant_ratio_le_four (by positivity) (by positivity) inv
    (by positivity) (by positivity) equation
  have bound := Real.log_le_log (by positivity) ratio
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at bound
  linarith

private theorem lowest_ternary_log_le (a A d g h C : ℕ)
    (hd : 0 < d) (hda : d ≤ a) (hg : g ≤ h) (hA : A = C + h)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) :
    (C : ℝ) * Real.log 3 ≤ Real.log 3 + Real.log a := by
  have ternary : (3 : ℝ)^C ≤ 3 * a := by
    exact_mod_cast (lowest_ternary_power_le a A d g h C hd hda hg hA equation).trans
      (Nat.mul_le_mul_left 3 hda)
  have hapos : (0 : ℝ) < a := by exact_mod_cast hd.trans_le hda
  have hlog := Real.log_le_log (by positivity) ternary
  rw [Real.log_pow, Real.log_mul (by norm_num) hapos.ne'] at hlog
  exact hlog

/-- The first-pass tail bound gives the coarse exponent bound used by the second pass. -/
theorem coarse_exponent_lt_700 (a A d g h C : ℕ) (ha : a < 10^55)
    (hd : 0 < d) (hda : d ≤ a) (hg : g ≤ h) (hA : A = C + h)
    (gap : (h : ℝ) * Real.log 3 < 320)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) : a < 700 := by
  have lg2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have bound := exponent_log_bound a A d g h hd equation
  have hlog := lowest_ternary_log_le a A d g h C hd hda hg hA equation
  have hAreal : (A : ℝ) = (C : ℝ) + h := by exact_mod_cast hA
  rw [hAreal, add_mul, show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at bound
  have apow : (a : ℝ) ≤ (2 : ℝ)^220 := by
    have hale : (a : ℝ) ≤ 10^55 := by exact_mod_cast ha.le
    refine hale.trans ?_
    have hpow : (10 : ℝ)^55 ≤ ((2 : ℝ)^4)^55 := by gcongr; norm_num
    rwa [← pow_mul] at hpow
  have hapos : (0 : ℝ) < a := by exact_mod_cast hd.trans_le hda
  have alog := Real.log_le_log hapos apow
  rw [Real.log_pow] at alog
  by_contra! h
  have lower : (700 : ℝ) ≤ a := by exact_mod_cast h
  have product := mul_le_mul_of_nonneg_right lower lg2
  push_cast at alog bound
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- The gap estimate from three Matveev steps implies the initial exponent bound. -/
theorem exponent_lt_initial_bound (a A d g h C : ℕ)
    (hd : 0 < d) (hda : d ≤ a) (hg : g ≤ h) (hA : A = C + h)
    (gap : (h : ℝ) * Real.log 3 ≤ (2 * 10^15 * (1 + Real.log a))^3)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) : a < 10^55 := by
  have aOne : (1 : ℝ) ≤ a := by exact_mod_cast hd.trans_le hda
  have logNonneg : 0 ≤ Real.log a := Real.log_nonneg aOne
  let S := 1 + Real.log (a : ℝ)
  have sOne : 1 ≤ S := by dsimp [S]; linarith
  have sCube : S ≤ S^3 := by
    calc
      _ = S * 1 := (mul_one S).symm
      _ ≤ S * S^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ sOne) (by linarith)
      _ = S^3 := by ring
  have constant : Real.log 3 + Real.log 4 + Real.log a ≤ 4 * S := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    dsimp [S]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have low := lowest_ternary_log_le a A d g h C hd hda hg hA equation
  have top := exponent_log_bound a A d g h hd equation
  have split : (A : ℝ) = (C : ℝ) + h := by exact_mod_cast hA
  rw [split, add_mul] at top
  have gap' : (h : ℝ) * Real.log 3 ≤ 8 * 10^45 * S^3 := by
    convert gap using 1
    dsimp [S]
    ring
  have lower := mul_le_mul_of_nonneg_left
    (show (69 : ℝ) / 100 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (show 0 ≤ (a : ℝ) by positivity)
  have cap : (a : ℝ) ≤ 20 * 10^45 * S^3 := by linarith
  have h := numerical_matveev_bound aOne cap
  exact_mod_cast h

#print axioms lowest_ternary_power_le
#print axioms coarse_exponent_lt_700
#print axioms exponent_lt_initial_bound

end A272615Reduction
