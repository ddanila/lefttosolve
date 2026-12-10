import Mathlib

namespace Erdos1052.PrimeSupportBound

/-- The factor in the unitary-divisor sum after division by the prime power. -/
def ratio (x : ℕ) : ℚ := 1 + 1 / (x : ℚ)

theorem ratio_le_of_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    ratio y ≤ ratio x := by
  unfold ratio
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  exact add_le_add_right (one_div_le_one_div_of_le hx' hxy') 1

/-- A lower bound on each remaining prime power gives an upper bound on their product of ratios. -/
theorem product_le_pow {minimum : ℕ} (hmin : 0 < minimum) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, minimum ≤ x) :
    (xs.map ratio).prod ≤ ratio minimum ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hfirst := ratio_le_of_le hmin (hxs x (by simp))
      have htail := ih (fun y hy => hxs y (by simp [hy]))
      have hnonneg : 0 ≤ ratio x := by unfold ratio; positivity
      have hpow : 0 ≤ ratio minimum ^ xs.length := by unfold ratio; positivity
      simpa [pow_succ'] using (mul_le_mul_of_nonneg_left htail hnonneg).trans
        (mul_le_mul_of_nonneg_right hfirst hpow)

/-- Solve the final two rational factors by a divisor of the indicated product. -/
theorem pair_identity {x y numerator denominator : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : denominator ≠ 0)
    (h : (1 + 1 / x) * (1 + 1 / y) = numerator / denominator) :
    ((numerator - denominator) * x - denominator) *
      ((numerator - denominator) * y - denominator) = numerator * denominator := by
  field_simp at h
  linear_combination (denominator - numerator) * h

/-- An explicit finite upper bound for the monotone search cutoff. -/
theorem one_add_pow_le {z : ℚ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (k : ℕ) :
    (1 + z)^k ≤ 1 + (2^k - 1) * z := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ (2 : ℚ)]
      have hk : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have hz2 : z*z ≤ z := by simpa using mul_le_mul_of_nonneg_left hz1 hz
      have h := mul_le_mul_of_nonneg_left hz2 (sub_nonneg.mpr hk)
      apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
      nlinarith only [h]

/-- Any valid suffix certifies the monotone cutoff test at its first power. -/
theorem cutoff_test {prefixRatio : ℚ} (hpartial : 0 ≤ prefixRatio)
    {x : ℕ} (hx : 0 < x) {xs : List ℕ}
    (hxs : ∀ y ∈ xs, x ≤ y) {slots : ℕ} (hslots : xs.length ≤ slots)
    (hbalance : prefixRatio * (xs.map ratio).prod = 2) :
    2 ≤ prefixRatio * ratio x ^ slots := by
  have hratio : 1 ≤ ratio x := by unfold ratio; linarith [show 0 ≤ 1 / (x : ℚ) by positivity]
  rw [← hbalance]
  exact mul_le_mul_of_nonneg_left
    ((product_le_pow hx xs hxs).trans (pow_le_pow_right₀ hratio hslots)) hpartial

/-- The ceiling used to make the candidate interval finite. -/
def cutoffCeiling (prefixRatio : ℚ) (slots : ℕ) : ℕ :=
  Nat.ceil (prefixRatio * (2^slots - 1) / (2 - prefixRatio))

theorem cutoff_le_ceiling {prefixRatio : ℚ} (hpartial : 0 ≤ prefixRatio) (hlt : prefixRatio < 2)
    {x slots : ℕ} (hx : 0 < x) (hcut : 2 ≤ prefixRatio * ratio x ^ slots) :
    x ≤ cutoffCeiling prefixRatio slots := by
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  have hxone : (1 : ℚ) ≤ x := by exact_mod_cast hx
  have hz1 : 1 / (x : ℚ) ≤ 1 := (div_le_iff₀ hxq).2 (by simpa using hxone)
  have he := one_add_pow_le (z := 1 / (x : ℚ)) (by positivity) hz1 slots
  have hle : (2 : ℚ) ≤ prefixRatio * (1 + (2^slots - 1) * (1 / (x : ℚ))) :=
    hcut.trans (mul_le_mul_of_nonneg_left he hpartial)
  have hmul := mul_le_mul_of_nonneg_right hle hxq.le
  have heq : (1 + (2^slots - 1) * (1 / (x : ℚ))) * x = x + (2^slots - 1) := by
    field_simp
  have hc : (x : ℚ) ≤ prefixRatio * (2^slots - 1) / (2 - prefixRatio) := by
    apply (le_div_iff₀ (sub_pos.mpr hlt)).2
    rw [mul_assoc, heq] at hmul
    nlinarith only [hmul]
  have hcast : (x : ℚ) ≤ (cutoffCeiling prefixRatio slots : ℚ) :=
    hc.trans (Nat.le_ceil _)
  exact Nat.cast_le.mp hcast

/-- The final slot has at most one possible value. -/
theorem final_power_eq {prefixRatio : ℚ} (hlt : prefixRatio < 2)
    {x : ℕ} (hx : 0 < x) (h : prefixRatio * ratio x = 2) :
    (x : ℚ) = prefixRatio / (2 - prefixRatio) := by
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr hlt))).2
  unfold ratio at h
  have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp at h
  linarith

/-- All candidates allowed by the monotone ratio test and a minimum power. -/
def nextPowers (prefixRatio : ℚ) (minimum slots : ℕ) : Finset ℕ :=
  (Finset.Icc minimum (cutoffCeiling prefixRatio slots)).filter
    (fun x => 2 ≤ prefixRatio * ratio x ^ slots)

theorem mem_nextPowers_of_balance {prefixRatio : ℚ} (hprefix : 0 ≤ prefixRatio)
    (hlt : prefixRatio < 2) {minimum x slots : ℕ} (hminimum : 0 < minimum)
    (hx : minimum ≤ x) {xs : List ℕ}
    (hxs : ∀ y ∈ xs, x ≤ y) (hslots : xs.length ≤ slots)
    (hbalance : prefixRatio * (xs.map ratio).prod = 2) :
    x ∈ nextPowers prefixRatio minimum slots := by
  have xpos := hminimum.trans_le hx
  have htest := cutoff_test hprefix xpos hxs hslots hbalance
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hx, cutoff_le_ceiling hprefix hlt xpos htest⟩, htest⟩

end Erdos1052.PrimeSupportBound
