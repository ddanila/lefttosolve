import Mathlib

namespace A272615Reduction

/-- Rational bound for the three bases 2, 3 and the correction ratio,
with H an upper bound on the logarithmic height of the last base. -/
noncomputable def threeBaseConstant (H : ℝ) : ℝ :=
  Real.exp 1 / 2 * (3 : ℝ) ^ (4.5 : ℝ) * 30^6 *
    max 1 (Real.log 2) * max 1 (Real.log 3) * max 1 H + 1

/-- The factor 10^14 used by the initial-bound proof is ample for the
rational specialization, even when p/q has not been reduced. -/
theorem three_base_constant_lt {p q : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (hpq : Real.log (max p q : ℕ) ≤ 2*(T+1)) :
    threeBaseConstant (Real.log (max p q : ℕ)) < (10 : ℝ)^14*(T+1) := by
  have he : Real.exp 1 / 2 ≤ 3 / 2 := by linarith [Real.exp_one_lt_three]
  have hthree : (3 : ℝ) ^ (4.5 : ℝ) ≤ 243 := by
    calc
      _ ≤ (3 : ℝ) ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 243 := by norm_num [Real.rpow_natCast]
  have hlog2 : max 1 (Real.log 2) ≤ 1 :=
    max_le le_rfl (by linarith [Real.log_two_lt_d9])
  have hlog3 : max 1 (Real.log 3) ≤ 2 :=
    max_le (by norm_num) (by linarith [Real.log_three_lt_d9])
  have hheight : max 1 (Real.log (max p q : ℕ)) ≤ 2*(T+1) :=
    max_le (by linarith) hpq
  have H : threeBaseConstant (Real.log (max p q : ℕ)) ≤
      (3/2)*243*(30:ℝ)^6*1*2*(2*(T+1))+1 := by
    unfold threeBaseConstant
    gcongr
  linarith

/-- Transfer a multiplicative bound in the format of Matveev.matveev_rat'
to the strict logarithmic inequality used by the A272615 proof. -/
theorem log_bound_of_three_base_estimate {p q : ℕ} {T B a error : ℝ}
    (hT : 0 ≤ T) (hpq : Real.log (max p q : ℕ) ≤ 2*(T+1))
    (hB : 1 ≤ B) (hBa : B ≤ a)
    (estimate : (Real.exp 1 * B)^(-threeBaseConstant (Real.log (max p q : ℕ))) ≤ error) :
    -(10 : ℝ)^14*(T+1)*(1+Real.log a) < Real.log error := by
  have hC := three_base_constant_lt hT hpq
  have hCpos : 0 ≤ threeBaseConstant (Real.log (max p q : ℕ)) := by
    have h2 : (0 : ℝ) ≤ max 1 (Real.log 2) := zero_le_one.trans (le_max_left _ _)
    have h3 : (0 : ℝ) ≤ max 1 (Real.log 3) := zero_le_one.trans (le_max_left _ _)
    have hH : (0 : ℝ) ≤ max 1 (Real.log (max p q : ℕ)) :=
      zero_le_one.trans (le_max_left _ _)
    unfold threeBaseConstant
    positivity
  have hBpos : 0 < B := by linarith
  have ha : 1 ≤ a := hB.trans hBa
  have haLog : 0 ≤ Real.log a := Real.log_nonneg ha
  have hBlog := Real.log_le_log hBpos hBa
  have hlower := Real.log_le_log
    (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hBpos) _) estimate
  rw [Real.log_rpow (mul_pos (Real.exp_pos _) hBpos), Real.log_mul (Real.exp_ne_zero _) hBpos.ne',
    Real.log_exp] at hlower
  have hprod := mul_le_mul_of_nonneg_left (show 1+Real.log B ≤ 1+Real.log a by linarith) hCpos
  have hstrict := mul_lt_mul_of_pos_right hC (show 0 < 1+Real.log a by linarith)
  nlinarith

#print axioms log_bound_of_three_base_estimate

end A272615Reduction
