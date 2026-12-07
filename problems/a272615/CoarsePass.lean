import Gaps
import CoarseTail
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

private theorem coarse_log_form_error_le_one {c : ℝ} (hc : 150 ≤ c) :
    18 * Real.exp (-c) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos c), one_mul]
  linarith [Real.add_one_le_exp c]

/-- The first pass bounds the second gap after the initial exponent estimate. -/
theorem coarse_second_gap (a A d g h : ℕ) (ha : a < 10^55)
    (hd : 0 < d) (hda : d < a) (hg : g ≤ h) (hh : 0 < h) (hhA : h ≤ A)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) :
    (h : ℝ) * Real.log 3 < 230 ∨
      ((d : ℝ) * Real.log 2 < 230 ∧ (g : ℝ) * Real.log 3 < 230) := by
  let D := (d : ℝ) * Real.log 2
  let G := (g : ℝ) * Real.log 3
  let H := (h : ℝ) * Real.log 3
  have lg3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hgH : G ≤ H := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) lg3
  have hm : |(a : ℝ)| ≤ 10^55 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast ha.le
  have hgA := hg.trans hhA
  have truncation (kd kg kh : Bool) (proper : ¬ (kd = true ∧ kg = true ∧ kh = true))
      (r c : ℝ) (rEq : rightCoefficient g h kg kh / leftCoefficient d kd = r)
      (hc : 150 ≤ c)
      (omitD : kd = false → c ≤ D) (omitG : kg = false → c ≤ G)
      (omitH : kh = false → c ≤ H) :
      ((a : ℝ) * (Real.log 2 / Real.log 3) - A - Real.log r / Real.log 3 ≠ 0) ∧
      |(a : ℝ) * (Real.log 2 / Real.log 3) - A - Real.log r / Real.log 3| ≤ 18 * Real.exp (-c) := by
    have nonzero := truncated_log_form_ne_zero a A d g h hd hda hgA hh hhA kd kg kh proper equation
    have err := truncated_ratio_error a A d g h hd hh kd kg kh c equation omitD omitG omitH
    rw [rEq] at nonzero err
    exact ⟨nonzero, log_form_of_near_ratio a A err.1 le_rfl le_rfl (coarse_log_form_error_le_one hc) err.2⟩
  have first : min D G < 150 := by
    by_contra! hmin
    have hd150 := hmin.trans (min_le_left D G)
    have hg150 := hmin.trans (min_le_right D G)
    have e := truncated_ratio_error a A d g h hd hh false false false 150 equation
      (fun _ => hd150) (fun _ => hg150) (fun _ => hg150.trans hgH)
    have ne := truncated_log_form_ne_zero a A d g h hd hda hgA hh hhA false false false (by simp) equation
    norm_num [rightCoefficient, leftCoefficient] at e ne
    have ha1 : 1 ≤ a := by omega
    have shift : ((a - 1 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - A =
        a * (Real.log 2 / Real.log 3) - A - Real.log 2 / Real.log 3 := by
      push_cast [Nat.cast_sub ha1]
      ring
    have ratioShift : (2 : ℝ)^a / (3 : ℝ)^A / 2 = 2^(a - 1) / 3^A := by
      rw [pow_sub₀ _ (by norm_num) ha1]
      norm_num
      ring
    rw [ratioShift] at e
    exact (not_lt_of_ge le_rfl)
      (first_gap_lt (a - 1) A 150 (by omega) (by rwa [shift]) e)
  have bounds : H < 230 ∨ (D < 230 ∧ G < 230) := by
    by_cases hH : H < 230
    · exact Or.inl hH
    · refine Or.inr ?_
      by_cases hgD : G ≤ D
      · have hg150 : G < 150 := by rwa [min_eq_right hgD] at first
        refine ⟨?_, hg150.trans (by norm_num)⟩
        by_contra! hd230
        have hg140 : g ≤ 140 := by
          by_contra! larger
          have lower : (141 : ℝ) ≤ g := by exact_mod_cast larger
          have product := mul_le_mul_of_nonneg_right lower lg3
          dsimp [G] at hg150
          linarith [Real.log_three_gt_d9]
        have e := truncation false true false (by simp) (rightCorrection g : ℝ) 230
          (by simp [rightCoefficient, leftCoefficient, rightCorrection])
          (by norm_num) (fun _ => hd230) (by simp) (fun _ => le_of_not_gt hH)
        exact exclude_coarse_one_correction (rightCorrection g) (a : ℤ) (A : ℤ)
          (by exact_mod_cast hm) (Or.inr ⟨g, hg140, rfl⟩)
          (by exact_mod_cast e.1) (by exact_mod_cast e.2)
      · have hd150 : D < 150 := by rwa [min_eq_left (le_of_not_ge hgD)] at first
        refine ⟨hd150.trans (by norm_num), ?_⟩
        by_contra! hg230
        have hd220 : d ≤ 220 := by
          by_contra! larger
          have lower : (221 : ℝ) ≤ d := by exact_mod_cast larger
          have product := mul_le_mul_of_nonneg_right lower (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
          dsimp [D] at hd150
          linarith [Real.log_two_gt_d9]
        have e := truncation true false false (by simp) (leftCorrection d : ℝ) 230
          (by simp [rightCoefficient, leftCoefficient, leftCorrection])
          (by norm_num) (by simp) (fun _ => hg230) (fun _ => hg230.trans hgH)
        exact exclude_coarse_one_correction (leftCorrection d) (a : ℤ) (A : ℤ)
          (by exact_mod_cast hm) (Or.inl ⟨d, hd, hd220, rfl⟩)
          (by exact_mod_cast e.1) (by exact_mod_cast e.2)
  exact bounds

/-- The first continued-fraction pass reduces the initial bound to below 700. -/
theorem coarse_from_initial (a A d g h C : ℕ) (ha : a < 10^55)
    (hd : 0 < d) (hda : d < a) (hg : g ≤ h) (hh : 0 < h) (hA : A = C + h)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) : a < 700 := by
  refine coarse_exponent_lt_700 a A d g h C ha hd hda.le hg hA ?_ equation
  have hhA : h ≤ A := by omega
  rcases coarse_second_gap a A d g h ha hd hda hg hh hhA equation with hH | ⟨hD, hG⟩
  · exact hH.trans (by norm_num)
  · by_contra! h55
    have hg212 : g ≤ 212 := by
      by_contra! larger
      have lower : (213 : ℝ) ≤ g := by exact_mod_cast larger
      have product := mul_le_mul_of_nonneg_right lower
        (Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num))
      linarith [Real.log_three_gt_d9]
    have hd335 : d ≤ 335 := by
      by_contra! larger
      have lower : (336 : ℝ) ≤ d := by exact_mod_cast larger
      have product := mul_le_mul_of_nonneg_right lower
        (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
      linarith [Real.log_two_gt_d9]
    have ef := truncated_ratio_error a A d g h hd hh true true false 320 equation
      (by simp) (by simp) (fun _ => h55)
    have ne := truncated_log_form_ne_zero a A d g h hd hda (hg.trans hhA) hh hhA
      true true false (by simp) equation
    have same : rightCoefficient g h true false / leftCoefficient d true = (mixedCorrections d g : ℝ) := by
      simp [rightCoefficient, leftCoefficient, mixedCorrections]
    rw [same] at ef ne
    have near := log_form_of_near_ratio a A ef.1 le_rfl le_rfl
      (coarse_log_form_error_le_one (by norm_num : (150 : ℝ) ≤ 320)) ef.2
    have hm : |(a : ℝ)| ≤ 10^55 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast ha.le
    exact exclude_coarse_tail d g hd hd335 hg212 (a : ℤ) (A : ℤ)
      (by exact_mod_cast hm) (by exact_mod_cast ne) (by exact_mod_cast near)

#print axioms lowest_ternary_power_le
#print axioms coarse_exponent_lt_700
#print axioms exponent_lt_initial_bound
#print axioms coarse_second_gap
#print axioms coarse_from_initial

end A272615Reduction
