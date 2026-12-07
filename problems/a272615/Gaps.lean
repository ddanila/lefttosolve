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

private theorem weighted_inverse_power {base : ℝ} (hb : base ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    base^n * (1 / base^k) = base^(n - k) := by
  rw [one_div, pow_sub₀ _ hb hk]

private theorem two_power_ne_three_power {i : ℕ} (hi : 0 < i) (j : ℕ) :
    (2 : ℝ)^i ≠ (3 : ℝ)^j := by
  intro equal
  have eqNat : (2 : ℕ)^i = (3 : ℕ)^j := by exact_mod_cast equal
  have even : Even ((2 : ℕ)^i) := Nat.even_pow.mpr ⟨by decide, hi.ne'⟩
  have odd : Odd ((3 : ℕ)^j) := (show Odd (3 : ℕ) by decide).pow
  exact (Nat.not_odd_iff_even.mpr (eqNat ▸ even)) odd

/-- No proper truncation of the three corrections has zero ratio error. -/
theorem truncated_ratio_ne_zero (a A d g h : ℕ) (hd : 0 < d) (hda : d < a)
    (hgA : g ≤ A) (hh : 0 < h) (hhA : h ≤ A)
    (keepD keepG keepH : Bool) (proper : ¬ (keepD = true ∧ keepG = true ∧ keepH = true))
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) :
    (2 : ℝ)^a / (3 : ℝ)^A /
      (rightCoefficient g h keepG keepH / leftCoefficient d keepD) - 1 ≠ 0 := by
  intro zero
  have nonneg2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have nonneg3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have positive := (truncated_ratio_error a A d g h hd hh keepD keepG keepH 0 equation
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)).1
  have lne : leftCoefficient d keepD ≠ 0 := by
    intro hz
    rw [hz, div_zero] at positive
    exact (lt_irrefl 0) positive
  have leading : (3 : ℝ)^A ≠ 0 := by positivity
  have same := (div_eq_iff positive.ne').mp (sub_eq_zero.mp zero)
  rw [one_mul, div_eq_div_iff leading lne,
    mul_comm (rightCoefficient g h keepG keepH) ((3 : ℝ)^A)] at same
  have leftTerm := weighted_inverse_power (base := 2) (by norm_num) hda.le
  have rightG := weighted_inverse_power (base := 3) (by norm_num) hgA
  have rightH := weighted_inverse_power (base := 3) (by norm_num) hhA
  rw [mul_sub, mul_sub, mul_sub, leftTerm, rightG, rightH] at equation
  have kept :
      (2 : ℝ)^a - (if keepD then (2 : ℝ)^(a-d) else 0) =
      (3 : ℝ)^A * 2 - (if keepG then (3 : ℝ)^(A-g) else 0) -
        (if keepH then (3 : ℝ)^(A-h) else 0) := by
    cases keepD <;> cases keepG <;> cases keepH <;>
      simpa only [leftCoefficient, rightCoefficient, Bool.false_eq_true, if_false, if_true,
        mul_sub, mul_one, mul_zero, sub_zero, leftTerm, rightG, rightH] using same
  have omitted :
      (if keepD then (0 : ℝ) else 2^(a-d)) =
      (if keepG then (0 : ℝ) else 3^(A-g)) + (if keepH then (0 : ℝ) else 3^(A-h)) := by
    cases keepD <;> cases keepG <;> cases keepH <;>
      simp only [Bool.false_eq_true, if_false, if_true] at kept ⊢ <;> linarith
  cases keepD <;> cases keepG <;> cases keepH <;>
    simp only [Bool.false_eq_true, if_false, if_true, sub_zero, add_zero, zero_add] at kept omitted
  · have aPos : 0 < a - 1 := by omega
    apply two_power_ne_three_power aPos A
    have split : (2 : ℝ)^(a - 1) * 2 = 2^a := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    linarith
  · exact two_power_ne_three_power (by omega : 0 < a - d) (A - g) omitted
  · exact two_power_ne_three_power (by omega : 0 < a - d) (A - h) omitted
  · exact (ne_of_gt (by positivity : 0 < (2 : ℝ)^(a-d))) omitted
  · exact (ne_of_lt (by positivity : 0 < (3 : ℝ)^(A-g) + 3^(A-h))) omitted
  · exact (ne_of_lt (by positivity : 0 < (3 : ℝ)^(A-g))) omitted
  · exact (ne_of_lt (by positivity : 0 < (3 : ℝ)^(A-h))) omitted
  · exact proper ⟨rfl, rfl, rfl⟩

/-- The normalized logarithmic form of every proper truncation is nonzero. -/
theorem truncated_log_form_ne_zero (a A d g h : ℕ) (hd : 0 < d) (hda : d < a)
    (hgA : g ≤ A) (hh : 0 < h) (hhA : h ≤ A)
    (keepD keepG keepH : Bool) (proper : ¬ (keepD = true ∧ keepG = true ∧ keepH = true))
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) :
    (a : ℝ) * (Real.log 2 / Real.log 3) - A -
      Real.log (rightCoefficient g h keepG keepH / leftCoefficient d keepD) / Real.log 3 ≠ 0 := by
  let r := rightCoefficient g h keepG keepH / leftCoefficient d keepD
  have nonneg2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have nonneg3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hr : 0 < r := (truncated_ratio_error a A d g h hd hh keepD keepG keepH 0 equation
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)).1
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  change (a : ℝ) * (Real.log 2 / Real.log 3) - A - Real.log r / Real.log 3 ≠ 0
  intro zero
  have hlog : Real.log ((2 : ℝ)^a / (3 : ℝ)^A / r) = 0 := by
    rw [Real.log_div (by positivity) hr.ne', Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    field_simp [h3] at zero
    linarith
  have hunit := Real.eq_one_of_pos_of_log_eq_zero (by positivity) hlog
  exact truncated_ratio_ne_zero a A d g h hd hda hgA hh hhA keepD keepG keepH proper equation
    (sub_eq_zero.mpr hunit)

/-- The lowest ternary power divides the binary difference after removing its power of two. -/
theorem three_pow_dvd_binary_gap (a A d g h C : ℕ)
    (hda : d ≤ a) (hg : g ≤ h) (hA : A = C + h)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) :
    (3 : ℕ)^C ∣ 2^d - 1 := by
  have asPower (x : ℝ) (hx : x ≠ 0) {n k : ℕ} (hk : k ≤ n) :
      x^n * (1 / x^k) = x^(n-k) := by rw [one_div, pow_sub₀ _ hx hk]
  have ghA : g ≤ A := by omega
  have hhA : h ≤ A := by omega
  rw [mul_sub, mul_sub, mul_sub, asPower _ (by norm_num) hda,
    asPower _ (by norm_num) ghA, asPower _ (by norm_num) hhA] at equation
  have eqNat : (2 : ℕ)^a + 3^(A-g) + 3^(A-h) = 2^(a-d) + 3^A * 2 := by
    exact_mod_cast (show (2 : ℝ)^a + 3^(A-g) + 3^(A-h) = 2^(a-d) + 3^A * 2 by linarith)
  have zg := (pow_dvd_pow (3 : ℕ) (show C ≤ A - g by omega)).modEq_zero_nat
  have zh := (pow_dvd_pow (3 : ℕ) (show C ≤ A - h by omega)).modEq_zero_nat
  have zA := (dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℕ) (show C ≤ A by omega)) 2).modEq_zero_nat
  have modEq : Nat.ModEq (3^C) (2^a) (2^(a-d)) := by
    have lhs := (Nat.ModEq.refl (2^a : ℕ)).add zg |>.add zh
    have rhs := (Nat.ModEq.refl (2^(a-d) : ℕ)).add zA
    rw [eqNat] at lhs
    simpa using lhs.symm.trans rhs
  have split : (2 : ℕ)^(a-d) * 2^d = 2^a := by rw [← pow_add, Nat.sub_add_cancel hda]
  have modEq' : Nat.ModEq (3^C) (2^(a-d) * 2^d) (2^(a-d) * 1) := by simpa [split] using modEq
  have coprime : Nat.Coprime (3^C) (2^(a-d)) := Nat.Coprime.pow _ _ (by decide)
  have residual := modEq'.cancel_left_of_coprime coprime
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp residual.symm

#print axioms inverse_power_le_gap
#print axioms dominant_ratio_le_four
#print axioms partial_ratio_error
#print axioms partial_ratio_ne_zero

#print axioms truncated_ratio_error
#print axioms truncated_ratio_ne_zero
#print axioms truncated_log_form_ne_zero
#print axioms three_pow_dvd_binary_gap

end A272615Reduction
