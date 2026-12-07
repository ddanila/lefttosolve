import CoarsePass

namespace A272615Reduction

/-- The rational specialization of the explicit Matveev estimate needed here.
The supplied numerator and denominator may have a common factor. -/
def RationalMatveevEstimate : Prop :=
  ∀ (a A p q : ℕ) (T : ℝ), 0 < A → A ≤ a → 0 < p → 0 < q → 0 ≤ T →
    Real.log p ≤ 2 * (T + 1) → Real.log q ≤ 2 * (T + 1) →
    ((2 : ℝ)^a / (3 : ℝ)^A * ((p : ℝ) / q) - 1 ≠ 0) →
    -(10 : ℝ)^14 * (T + 1) * (1 + Real.log a) <
      Real.log |(2 : ℝ)^a / (3 : ℝ)^A * ((p : ℝ) / q) - 1|

private theorem retained_power_bound {b T : ℝ} (hb : 0 < b) (n : ℕ) (keep : Bool)
    (hT : 0 ≤ T) (gap : keep = true → (n : ℝ) * Real.log b ≤ T) :
    (if keep then b^n else 1) ≤ Real.exp T := by
  cases keep
  · simpa using Real.one_le_exp_iff.mpr hT
  · simpa only [Bool.true_eq, if_true, Real.exp_nat_mul, Real.exp_log hb] using
      Real.exp_le_exp.mpr (gap rfl)

private theorem third_base_height (d g h : ℕ) (hd : 0 < d) (kd kg : Bool) (T : ℝ)
    (hT : 0 ≤ T) (boundD : kd = true → (d : ℝ) * Real.log 2 ≤ T)
    (boundG : kg = true → (g : ℝ) * Real.log 3 ≤ T) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧
      leftCoefficient d kd / rightCoefficient g h kg false = (p : ℝ) / q ∧
      Real.log p ≤ 2 * (T + 1) ∧ Real.log q ≤ 2 * (T + 1) := by
  let L : ℕ := if kd then 2^d else 1
  let R : ℕ := if kg then 3^g else 1
  let l : ℕ := if kd then L - 1 else 1
  let r : ℕ := if kg then 2 * R - 1 else 2
  have hL : 0 < L := by cases kd <;> simp [L]
  have hR : 0 < R := by cases kg <;> simp [R]
  have hLlarge : 1 < (2 : ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have hl : 0 < l := by
    cases kd
    · simp [l]
    · simp only [l, L, if_true]
      omega
  have hr : 0 < r := by
    cases kg
    · simp [r]
    · have hp : 0 < (3 : ℕ)^g := by positivity
      simp only [r, R, if_true]
      omega
  have hlL : l ≤ L := by cases kd <;> simp [l, L]
  have hrR : r ≤ 2 * R := by cases kg <;> simp [r, R]
  have eqL : leftCoefficient d kd = (l : ℝ) / L := by
    cases kd
    · simp [leftCoefficient, l, L]
    · simp only [leftCoefficient, l, L, if_true]
      rw [Nat.cast_sub (by omega : 1 ≤ (2 : ℕ)^d)]
      push_cast
      field_simp
  have eqR : rightCoefficient g h kg false = (r : ℝ) / R := by
    cases kg
    · simp [rightCoefficient, r, R]
    · have hR' : 1 ≤ (2 : ℕ) * 3^g := by
        have : 0 < (3 : ℕ)^g := by positivity
        omega
      simp only [rightCoefficient, r, R, Bool.false_eq_true, if_true, if_false, sub_zero]
      rw [Nat.cast_sub hR']
      push_cast
      field_simp
  have Lbound : (L : ℝ) ≤ Real.exp T := by
    cases kd <;> simpa [L] using retained_power_bound (by norm_num : (0 : ℝ) < 2) d _ hT boundD
  have Rbound : (R : ℝ) ≤ Real.exp T := by
    cases kg <;> simpa [R] using retained_power_bound (by norm_num : (0 : ℝ) < 3) g _ hT boundG
  have grid : (L : ℝ) * R ≤ Real.exp (2 * T) := by
    rw [two_mul, Real.exp_add]
    exact mul_le_mul Lbound Rbound (by positivity) (Real.exp_pos T).le
  have height (n : ℕ) (hn : 0 < n) (cap : (n : ℝ) ≤ 2 * Real.exp (2 * T)) :
      Real.log n ≤ 2 * (T + 1) := by
    have le := Real.log_le_log (by positivity) cap
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at le
    linarith [Real.log_two_lt_d9]
  refine ⟨l * R, L * r, Nat.mul_pos hl hR, Nat.mul_pos hL hr, ?_, ?_, ?_⟩
  · rw [eqL, eqR]
    push_cast
    field_simp
  · apply height _ (Nat.mul_pos hl hR)
    have hcast : ((l * R : ℕ) : ℝ) ≤ (L : ℝ) * R := by exact_mod_cast Nat.mul_le_mul_right R hlL
    exact hcast.trans (grid.trans (by linarith [Real.exp_pos (2 * T)]))
  · apply height _ (Nat.mul_pos hL hr)
    have hcast : ((L * r : ℕ) : ℝ) ≤ (L : ℝ) * (2 * (R : ℝ)) := by
      exact_mod_cast Nat.mul_le_mul_left L hrR
    calc
      _ ≤ _ := hcast
      _ = 2 * ((L : ℝ) * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left grid (by norm_num)

private theorem ternary_index_le_binary (a A d g h : ℕ) (hh : 0 < h)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) : A ≤ a := by
  have hG : 1 / (3 : ℝ)^g ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := g)
  have hpos : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hH := inverse_power_le_gap (base := 3) (by norm_num) h
    (show Real.log 3 ≤ h * Real.log 3 from
      le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) hpos)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), ← one_div] at hH
  have right := mul_le_mul_of_nonneg_left (show 2 / 3 ≤ (2 : ℝ) - 1 / 3^g - 1 / 3^h by linarith)
    (show 0 ≤ (3 : ℝ)^A by positivity)
  have left := mul_le_mul_of_nonneg_left (show 1 - 1 / (2 : ℝ)^d ≤ 1 by
    linarith [show 0 ≤ 1 / (2 : ℝ)^d by positivity]) (show 0 ≤ (2 : ℝ)^a by positivity)
  by_contra! hContra
  have p3 : (3 : ℝ)^(a+1) ≤ 3^A := pow_le_pow_right₀ (by norm_num) (by omega)
  have p2 : (2 : ℝ)^a ≤ 3^a := by gcongr; norm_num
  rw [pow_succ] at p3
  linarith [show 0 < (2 : ℝ)^a by positivity]

private theorem gap_comparison (matveev : RationalMatveevEstimate)
    (a A d g h : ℕ) (hd : 0 < d) (hda : d < a) (hg : g ≤ h) (hh : 0 < h) (hhA : h ≤ A)
    (haA : A ≤ a)
    (kd kg : Bool) (T U : ℝ) (hT : 0 ≤ T)
    (boundD : kd = true → (d : ℝ) * Real.log 2 ≤ T)
    (boundG : kg = true → (g : ℝ) * Real.log 3 ≤ T)
    (omitD : kd = false → U ≤ (d : ℝ) * Real.log 2)
    (omitG : kg = false → U ≤ (g : ℝ) * Real.log 3)
    (omitH : U ≤ (h : ℝ) * Real.log 3)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) :
    U < (10 : ℝ)^15 * (1 + Real.log a) * (T + 1) := by
  obtain ⟨p, q, hp, hq, ratio, hpBound, hqBound⟩ :=
    third_base_height d g h hd kd kg T hT boundD boundG
  have err := (truncated_ratio_error a A d g h hd hh kd kg false U equation
    omitD omitG (fun _ => omitH)).2
  have nz := truncated_ratio_ne_zero a A d g h hd hda (hg.trans hhA) hh hhA kd kg false
    (by simp) equation
  rw [div_div_eq_mul_div, mul_div_assoc, ratio] at err nz
  have low := matveev a A p q T (hh.trans_le hhA) haA hp hq hT hpBound hqBound nz
  have high := Real.log_le_log (abs_pos.mpr nz) err
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at high
  have aOne : (1 : ℝ) ≤ a := by exact_mod_cast hd.trans hda
  have logNonneg : 0 ≤ Real.log a := Real.log_nonneg aOne
  have size : (1 : ℝ) ≤ (1 + Real.log a) * (T + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)]

/-- Applying the specialized Matveev estimate at most three times yields the initial bound. -/
theorem initial_bound_of_matveev (matveev : RationalMatveevEstimate)
    (a A d g h C : ℕ) (hd : 0 < d) (hda : d < a) (hg : g ≤ h) (hh : 0 < h)
    (hA : A = C + h)
    (equation : (2 : ℝ)^a * (1 - 1 / (2 : ℝ)^d) =
      (3 : ℝ)^A * (2 - 1 / (3 : ℝ)^g - 1 / (3 : ℝ)^h)) : a < 10^55 := by
  apply exponent_lt_initial_bound a A d g h C hd hda.le hg hA _ equation
  let D := (d : ℝ) * Real.log 2
  let G := (g : ℝ) * Real.log 3
  let H := (h : ℝ) * Real.log 3
  let B := (10 : ℝ)^15 * (1 + Real.log a)
  have Apos : h ≤ A := by omega
  have Ale : A ≤ a := ternary_index_le_binary a A d g h hh equation
  have aOne : (1 : ℝ) ≤ a := by exact_mod_cast hd.trans hda
  have bOne : 1 ≤ B := by
    have nonneg := Real.log_nonneg aOne
    dsimp [B]
    linarith
  have GtoH : G ≤ H := mul_le_mul_of_nonneg_right (by exact_mod_cast hg)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  have step (kd kg : Bool) (T U : ℝ) (hT : 0 ≤ T)
      (boundD : kd = true → D ≤ T) (boundG : kg = true → G ≤ T)
      (omitD : kd = false → U ≤ D) (omitG : kg = false → U ≤ G) (omitH : U ≤ H) :
      U < B * (T + 1) :=
    gap_comparison matveev a A d g h hd hda hg hh Apos Ale kd kg T U hT
      boundD boundG omitD omitG omitH equation
  have first : min D G < B := by
    simpa using step false false 0 (min D G) (by norm_num) (by simp) (by simp)
      (fun _ => min_le_left D G) (fun _ => min_le_right D G)
      ((min_le_right D G).trans GtoH)
  have bSquare : B ≤ B^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (by linarith) bOne
  have bCube : B ≤ B^3 := by
    calc
      B ≤ B^2 := bSquare
      _ ≤ B^3 := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) bOne
  have previousStep : B * (2 * B + 1) ≤ (2 * B)^2 := by nlinarith
  have lastStep : B * ((2 * B)^2 + 1) ≤ (2 * B)^3 := by nlinarith
  change H ≤ (2 * 10^15 * (1 + Real.log a))^3
  rw [show (2 : ℝ) * 10^15 * (1 + Real.log a) = 2 * B by dsimp [B]; ring]
  by_cases small : H ≤ (2 * B)^2
  · exact small.trans (by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) (by linarith))
  · have hs : (2 * B)^2 ≤ H := le_of_lt (lt_of_not_ge small)
    have limits : D ≤ (2 * B)^2 ∧ G ≤ (2 * B)^2 := by
      by_cases order : D ≤ G
      · have dSmall : D < B := by simpa [min_eq_left order] using first
        refine ⟨?_, ?_⟩
        · nlinarith
        · by_contra! hG
          have out := step true false (2 * B) ((2 * B)^2) (by linarith)
            (fun _ => by linarith) (by simp) (by simp) (fun _ => hG.le) hs
          exact (not_lt_of_ge previousStep) out
      · have gSmall : G < B := by simpa [min_eq_right (le_of_not_ge order)] using first
        refine ⟨?_, ?_⟩
        · by_contra! hD
          have out := step false true (2 * B) ((2 * B)^2) (by linarith)
            (by simp) (fun _ => by linarith) (fun _ => hD.le) (by simp) hs
          exact (not_lt_of_ge previousStep) out
        · nlinarith
    have out := step true true ((2 * B)^2) H (by positivity)
      (fun _ => limits.1) (fun _ => limits.2) (by simp) (by simp) le_rfl
    exact out.le.trans lastStep

#print axioms third_base_height
#print axioms ternary_index_le_binary
#print axioms initial_bound_of_matveev

end A272615Reduction
