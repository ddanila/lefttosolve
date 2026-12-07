import ContinuedFraction
import Gaps

namespace A272615Reduction

private theorem log_form_error_le_one {c : ℝ} (hc : 20 ≤ c) :
    18 * Real.exp (-c) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos c), one_mul]
  linarith [Real.add_one_le_exp c]

/-- The second pass bounds the last ternary gap, conditional on the coarse exponent bound. -/
theorem small_pass_ternary_gap (a A d g h : ℕ) (ha : a < 700)
    (hd : 0 < d) (hda : d < a) (hg : g ≤ h) (hh : 0 < h) (hhA : h ≤ A)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) :
    (h : ℝ) * Real.log 3 < 55 := by
  let D := (d : ℝ) * Real.log 2
  let G := (g : ℝ) * Real.log 3
  let H := (h : ℝ) * Real.log 3
  have lg3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hgH : G ≤ H := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) lg3
  have hm : |(a : ℝ)| ≤ 700 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast ha.le
  have hgA := hg.trans hhA
  have truncation (kd kg kh : Bool) (proper : ¬ (kd = true ∧ kg = true ∧ kh = true))
      (r c : ℝ) (rEq : rightCoefficient g h kg kh / leftCoefficient d kd = r)
      (hc : 20 ≤ c)
      (omitD : kd = false → c ≤ D) (omitG : kg = false → c ≤ G)
      (omitH : kh = false → c ≤ H) :
      ((a : ℝ) * (Real.log 2 / Real.log 3) - A - Real.log r / Real.log 3 ≠ 0) ∧
      |(a : ℝ) * (Real.log 2 / Real.log 3) - A - Real.log r / Real.log 3| ≤ 18 * Real.exp (-c) := by
    have nonzero := truncated_log_form_ne_zero a A d g h hd hda hgA hh hhA kd kg kh proper equation
    have err := truncated_ratio_error a A d g h hd hh kd kg kh c equation omitD omitG omitH
    rw [rEq] at nonzero err
    exact ⟨nonzero, log_form_of_near_ratio a A err.1 le_rfl le_rfl (log_form_error_le_one hc) err.2⟩
  have first : min D G < 20 := by
    by_contra! hmin
    have hd20 := hmin.trans (min_le_left D G)
    have hg20 := hmin.trans (min_le_right D G)
    have e := truncated_ratio_error a A d g h hd hh false false false 20 equation
      (fun _ => hd20) (fun _ => hg20) (fun _ => hg20.trans hgH)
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
      (small_gap_lt (a - 1) A 20 (by omega) (by rwa [shift]) e)
  have bounds : H < 38 ∨ (D < 38 ∧ G < 38) := by
    by_cases hH : H < 38
    · exact Or.inl hH
    · refine Or.inr ?_
      by_cases hgD : G ≤ D
      · have hg20 : G < 20 := by rwa [min_eq_right hgD] at first
        refine ⟨?_, hg20.trans (by norm_num)⟩
        by_contra! hd38
        have hg19 : g ≤ 19 := by
          by_contra! larger
          have lower : (20 : ℝ) ≤ g := by exact_mod_cast larger
          have product := mul_le_mul_of_nonneg_right lower lg3
          dsimp [G] at hg20
          linarith [Real.log_three_gt_d9]
        have e := truncation false true false (by simp) (rightCorrection g : ℝ) 38
          (by simp [rightCoefficient, leftCoefficient, rightCorrection])
          (by norm_num) (fun _ => hd38) (by simp) (fun _ => le_of_not_gt hH)
        exact exclude_small_one_correction (rightCorrection g) (a : ℤ) (A : ℤ)
          (by exact_mod_cast hm) (Or.inr ⟨g, hg19, rfl⟩)
          (by exact_mod_cast e.1) (by exact_mod_cast e.2)
      · have hd20 : D < 20 := by rwa [min_eq_left (le_of_not_ge hgD)] at first
        refine ⟨hd20.trans (by norm_num), ?_⟩
        by_contra! hg38
        have hd30 : d ≤ 30 := by
          by_contra! larger
          have lower : (31 : ℝ) ≤ d := by exact_mod_cast larger
          have product := mul_le_mul_of_nonneg_right lower (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
          dsimp [D] at hd20
          linarith [Real.log_two_gt_d9]
        have e := truncation true false false (by simp) (leftCorrection d : ℝ) 38
          (by simp [rightCoefficient, leftCoefficient, leftCorrection])
          (by norm_num) (by simp) (fun _ => hg38) (fun _ => hg38.trans hgH)
        exact exclude_small_one_correction (leftCorrection d) (a : ℤ) (A : ℤ)
          (by exact_mod_cast hm) (Or.inl ⟨d, hd, hd30, rfl⟩)
          (by exact_mod_cast e.1) (by exact_mod_cast e.2)
  rcases bounds with hH | ⟨hD, hG⟩
  · exact hH.trans (by norm_num)
  · by_contra! h55
    have hd55 : d ≤ 55 := by
      by_contra! larger
      have lower : (56 : ℝ) ≤ d := by exact_mod_cast larger
      have product := mul_le_mul_of_nonneg_right lower (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
      dsimp [D] at hD
      linarith [Real.log_two_gt_d9]
    have hg35 : g ≤ 35 := by
      by_contra! larger
      have lower : (36 : ℝ) ≤ g := by exact_mod_cast larger
      have product := mul_le_mul_of_nonneg_right lower lg3
      dsimp [G] at hG
      linarith [Real.log_three_gt_d9]
    have e := truncation true true false (by simp) (mixedCorrections d g : ℝ) 55
      (by simp [rightCoefficient, leftCoefficient, mixedCorrections])
      (by norm_num) (by simp) (by simp) (fun _ => h55)
    exact exclude_small_mixed d g hd hd55 hg35 (a : ℤ) (A : ℤ)
      (by exact_mod_cast hm) (by exact_mod_cast e.1) (by exact_mod_cast e.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem small_power_residues :
    ∀ i : Fin 699, ¬ Nat.ModEq (3^7) (2^(i.val + 1)) 1 := by
  decide +kernel

/-- Below exponent 700, the smaller ternary exponent is at most six. -/
theorem small_pass_ternary_exponent_le_six (a A d g h C : ℕ) (ha : a < 700)
    (hd : 0 < d) (hda : d < a) (hg : g ≤ h) (hA : A = C + h)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) : C ≤ 6 := by
  by_contra! hC
  have asPower (x : ℝ) (hx : x ≠ 0) {n k : ℕ} (hk : k ≤ n) :
      x^n * (1 / x^k) = x^(n-k) := by rw [one_div, pow_sub₀ _ hx hk]
  have ghA : g ≤ A := by omega
  have hhA : h ≤ A := by omega
  rw [mul_sub, mul_sub, mul_sub, asPower _ (by norm_num) hda.le,
    asPower _ (by norm_num) ghA, asPower _ (by norm_num) hhA] at equation
  have eqNat : (2 : ℕ)^a + 3^(A-g) + 3^(A-h) = 2^(a-d) + 3^A * 2 := by
    exact_mod_cast (show (2 : ℝ)^a + 3^(A-g) + 3^(A-h) = 2^(a-d) + 3^A * 2 by linarith)
  have zg := (pow_dvd_pow (3 : ℕ) (show 7 ≤ A - g by omega)).modEq_zero_nat
  have zh := (pow_dvd_pow (3 : ℕ) (show 7 ≤ A - h by omega)).modEq_zero_nat
  have zA := (dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℕ) (show 7 ≤ A by omega)) 2).modEq_zero_nat
  have modEq : Nat.ModEq (3^7) (2^a) (2^(a-d)) := by
    have lhs := (Nat.ModEq.refl (2^a : ℕ)).add zg |>.add zh
    have rhs := (Nat.ModEq.refl (2^(a-d) : ℕ)).add zA
    rw [eqNat] at lhs
    simpa using lhs.symm.trans rhs
  have split : (2 : ℕ)^(a-d) * 2^d = 2^a := by rw [← pow_add, Nat.sub_add_cancel hda.le]
  have modEq' : Nat.ModEq (3^7) (2^(a-d) * 2^d) (2^(a-d) * 1) := by simpa [split] using modEq
  have coprime : Nat.Coprime (3^7) (2^(a-d)) := Nat.Coprime.pow _ _ (by decide)
  have residual := modEq'.cancel_left_of_coprime coprime
  let i : Fin 699 := ⟨d - 1, by omega⟩
  have hi : i.val + 1 = d := by dsimp [i]; omega
  exact small_power_residues i (by rwa [hi])

/-- The gap bound and the bound on the lowest ternary exponent imply a < 92. -/
theorem small_pass_exponent_lt_92 (a A d g h C : ℕ) (ha : a < 700)
    (hd : 0 < d) (hda : d < a) (hg : g ≤ h) (hh : 0 < h) (hA : A = C + h)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) : a < 92 := by
  have lg2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have lg3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have gap := small_pass_ternary_gap a A d g h ha hd hda hg hh (by omega) equation
  have dreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have inv : 1 / (2 : ℝ)^d ≤ 1 / 2 := by
    have le := inverse_power_le_gap (base := 2) (by norm_num) d
      (show Real.log 2 ≤ d * Real.log 2 from le_mul_of_one_le_left lg2 dreal)
    rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at le
  have ratio := dominant_ratio_le_four (by positivity) (by positivity) inv
    (by positivity) (by positivity) equation
  have bound := Real.log_le_log (by positivity) ratio
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at bound
  have hAreal : (A : ℝ) = (C : ℝ) + h := by exact_mod_cast hA
  rw [hAreal, add_mul] at bound
  have hC := small_pass_ternary_exponent_le_six a A d g h C ha hd hda hg hA equation
  have hCreal : (C : ℝ) ≤ 6 := by exact_mod_cast hC
  have hCprod := mul_le_mul_of_nonneg_right hCreal lg3
  apply exponent_lt_92
  linarith

#print axioms small_pass_ternary_gap
#print axioms small_pass_ternary_exponent_le_six
#print axioms small_pass_exponent_lt_92

end A272615Reduction
