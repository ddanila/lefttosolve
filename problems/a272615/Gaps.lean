import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace A272615Reduction

/-- A correction whose logarithmic gap is at least G is bounded by exp(-G). -/
theorem inverse_power_le_gap {base G : ℝ} (hb : 0 < base) (n : ℕ)
    (gap : G ≤ (n : ℝ) * Real.log base) : 1 / base ^ n ≤ Real.exp (-G) := by
  calc
    _ = Real.exp (-(n : ℝ) * Real.log base) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hb, one_div]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The full equation bounds the ratio of the dominant terms by four. -/
theorem dominant_ratio_le_four {x y u v w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : u ≤ 1 / 2) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (equation : x * (1 - u) = y * (2 - v - w)) : x / y ≤ 4 := by
  rw [div_le_iff₀ hy]
  have hl := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - u by linarith) hx.le
  have hr := mul_le_mul_of_nonneg_left (show 2 - v - w ≤ 2 by linarith) hy.le
  linarith

/-- The terms omitted on each side bound the error of the partial ratio. -/
theorem partial_ratio_error {x y l r u v w G : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hr : 2 / 3 ≤ r) (ratio : x / y ≤ 4)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (uBound : u ≤ Real.exp (-G)) (vBound : v ≤ Real.exp (-G))
    (wBound : w ≤ Real.exp (-G))
    (equation : x * (l - u) = y * (r - v - w)) :
    |(x / y) * l / r - 1| ≤ 9 * Real.exp (-G) := by
  have hr' : 0 < r := by linarith
  have hxy : 0 ≤ x / y := (div_pos hx hy).le
  have balance : (x / y) * (l - u) = r - v - w := by
    rw [div_mul_eq_mul_div, div_eq_iff hy.ne']
    linarith
  have rewrite : (x / y) * l / r - 1 = ((x / y) * u - (v + w)) / r := by
    field_simp [hr'.ne']
    linarith [balance]
  rw [rewrite, abs_div, abs_of_pos hr', div_le_iff₀ hr']
  calc
    _ ≤ |(x / y) * u| + |v + w| := abs_sub _ _
    _ = (x / y) * u + (v + w) := by
      rw [abs_of_nonneg (mul_nonneg hxy hu), abs_of_nonneg (add_nonneg hv hw)]
    _ ≤ 6 * Real.exp (-G) := by
      have left := mul_le_mul ratio uBound hu (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    _ ≤ 9 * Real.exp (-G) * r := by
      calc
        _ = (9 * Real.exp (-G)) * (2 / 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

/-- If the omitted terms differ across the two sides, the partial ratio is nonzero. -/
theorem partial_ratio_ne_zero {x y l r u v w : ℝ}
    (hy : 0 < y) (hr : 0 < r)
    (equation : x * (l - u) = y * (r - v - w))
    (omitted : x * u ≠ y * (v + w)) :
    (x / y) * l / r - 1 ≠ 0 := by
  intro zero
  have equal : (x / y) * l = r := by
    have united := sub_eq_zero.mp zero
    exact (div_eq_iff hr.ne').mp united |>.trans (one_mul r)
  rw [div_mul_eq_mul_div, div_eq_iff hy.ne'] at equal
  apply omitted
  linarith [equation, equal]

/-- The coefficient of the surviving left leading term. -/
noncomputable def leftCoefficient (d : ℕ) (keep : Bool) : ℝ :=
  1 - (if keep then 1 / (2 : ℝ)^d else 0)

/-- The coefficient of the surviving right leading term. -/
noncomputable def rightCoefficient (g h : ℕ) (keepG keepH : Bool) : ℝ :=
  2 - (if keepG then 1 / (3 : ℝ)^g else 0) - (if keepH then 1 / (3 : ℝ)^h else 0)

private theorem omitted_le {base G : ℝ} (hb : 0 < base) (n : ℕ) (keep : Bool)
    (gap : keep = false → G ≤ (n : ℝ) * Real.log base) :
    (if keep then 0 else 1 / base^n) ≤ Real.exp (-G) := by
  cases keep
  · simpa using inverse_power_le_gap hb n (gap rfl)
  · simpa using (Real.exp_pos (-G)).le

private theorem inverse_power_le_one {base : ℝ} (hb : 1 ≤ base) (n : ℕ) :
    1 / base^n ≤ 1 :=
  (div_le_iff₀ (by positivity : 0 < base^n)).2 (by simpa using one_le_pow₀ hb)

private theorem inverse_power_le_base {base : ℝ} (hb : 1 ≤ base) {n : ℕ} (hn : 0 < n) :
    1 / base^n ≤ 1 / base := by
  have hp : 0 < base := by linarith
  apply div_le_div_of_nonneg_left zero_le_one hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  exact le_mul_of_one_le_left hp.le (one_le_pow₀ hb)

/-- The actual correction coefficients satisfy the ratio error bound whenever
 every omitted gap is at least G. -/
theorem truncated_ratio_error (a A d g h : ℕ) (hd : 0 < d) (hh : 0 < h)
    (keepD keepG keepH : Bool) (G : ℝ)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h))
    (gapD : keepD = false → G ≤ (d : ℝ) * Real.log 2)
    (gapG : keepG = false → G ≤ (g : ℝ) * Real.log 3)
    (gapH : keepH = false → G ≤ (h : ℝ) * Real.log 3) :
    0 < rightCoefficient g h keepG keepH / leftCoefficient d keepD ∧
    |(2 : ℝ)^a / (3 : ℝ)^A /
      (rightCoefficient g h keepG keepH / leftCoefficient d keepD) - 1| ≤ 9 * Real.exp (-G) := by
  let u := if keepD then 0 else 1 / (2 : ℝ)^d
  let v := if keepG then 0 else 1 / (3 : ℝ)^g
  let w := if keepH then 0 else 1 / (3 : ℝ)^h
  have ud := inverse_power_le_base (by norm_num : (1 : ℝ) ≤ 2) hd
  have vh := inverse_power_le_base (by norm_num : (1 : ℝ) ≤ 3) hh
  have vg := inverse_power_le_one (by norm_num : (1 : ℝ) ≤ 3) g
  have hleft : 0 < leftCoefficient d keepD := by
    cases keepD <;> simp [leftCoefficient, one_div] at ud ⊢
    linarith
  have hright : 2 / 3 ≤ rightCoefficient g h keepG keepH := by
    cases keepG <;> cases keepH <;> simp [rightCoefficient, one_div] at vh vg ⊢ <;>
      linarith
  have hrightPos : 0 < rightCoefficient g h keepG keepH := by linarith
  have eqL : leftCoefficient d keepD - u = 1 - 1 / (2 : ℝ)^d := by
    cases keepD <;> simp [leftCoefficient, u]
  have eqR : rightCoefficient g h keepG keepH - v - w =
      2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h := by
    cases keepG <;> cases keepH <;> simp [rightCoefficient, v, w]
    ring
  have error := partial_ratio_error (l := leftCoefficient d keepD)
    (r := rightCoefficient g h keepG keepH) (u := u) (v := v) (w := w)
    (show 0 < (2 : ℝ)^a by positivity) (show 0 < (3 : ℝ)^A by positivity) hright
    (dominant_ratio_le_four (by positivity) (by positivity) ud
      (by positivity) (by positivity) equation)
    (by dsimp [u]; split <;> positivity)
    (by dsimp [v]; split <;> positivity)
    (by dsimp [w]; split <;> positivity)
    (omitted_le (by norm_num) d keepD gapD) (omitted_le (by norm_num) g keepG gapG)
    (omitted_le (by norm_num) h keepH gapH) (by rw [eqL, eqR]; exact equation)
  refine ⟨div_pos hrightPos hleft, ?_⟩
  rwa [div_div_eq_mul_div]

#print axioms inverse_power_le_gap
#print axioms dominant_ratio_le_four
#print axioms partial_ratio_error
#print axioms partial_ratio_ne_zero

#print axioms truncated_ratio_error

end A272615Reduction
