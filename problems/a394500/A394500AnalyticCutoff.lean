import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace A394500

private theorem log_cutoff_lt : Real.log 14369 < 9.573 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := 9.573) (by norm_num) 23)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Campbell's size condition and linear lower bound at the primorial cutoff. -/
theorem progression_log_cutoff {q y : ℝ} (hq : 14369 ≤ q)
    (hy : 0.985 * q - Real.log q ≤ y) :
    16 * 9.645908801 * (Real.log q) ^ 2 ≤ y ∧ 0.984 * q ≤ y := by
  let t := Real.sqrt (q / 14369)
  have ht1 : 1 ≤ t := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have htpos : 0 < t := by linarith
  have htq : t ^ 2 = q / 14369 := Real.sq_sqrt (by positivity)
  have hqpos : 0 < q := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hqeq : q = 14369 * t ^ 2 := by linarith
  have hlog :
      Real.log q = Real.log 14369 + 2 * Real.log t := by
    conv_lhs => rw [hqeq]
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ htpos.ne'), Real.log_pow]
    norm_num
  have hlogt := Real.log_le_sub_one_of_pos htpos
  have hupper : Real.log q ≤ 9.573 * t := by
    nlinarith [log_cutoff_lt]
  have hsq : (Real.log q) ^ 2 ≤ (9.573 * t) ^ 2 :=
    pow_le_pow_left₀ hlogq hupper 2
  have ht_le : t ≤ t ^ 2 := by nlinarith [mul_nonneg htpos.le (sub_nonneg.mpr ht1)]
  have hconst : 16 * 9.645908801 * (9.573 : ℝ) ^ 2 + 9.573 ≤ 0.985 * 14369 := by
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hconst (sq_nonneg t)
  constructor
  · have hsq' := mul_le_mul_of_nonneg_left hsq (by norm_num :
      (0 : ℝ) ≤ 16 * 9.645908801)
    nlinarith
  · nlinarith

/-- The ordinary theta lower bound gives both logarithmic conditions for x = (q−1)#. -/
theorem progression_primorial_cutoff {q : ℕ} (hq : q.Prime) (hqmin : 14369 ≤ q)
    (hθ : 0.985 * (q : ℝ) ≤ Chebyshev.theta q) :
    let y := Real.log (primorial (q - 1) : ℝ)
    16 * 9.645908801 * (Real.log q) ^ 2 ≤ y ∧ 0.984 * (q : ℝ) ≤ y := by
  have hins : Nat.primesLE q = insert q (Nat.primesLE (q - 1)) := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_insert]
    constructor
    · rintro ⟨hle, hp⟩
      by_cases he : p = q
      · exact Or.inl he
      · exact Or.inr ⟨by omega, hp⟩
    · rintro (rfl | ⟨hle, hp⟩)
      · exact ⟨le_rfl, hq⟩
      · exact ⟨by omega, hp⟩
  have hnot : q ∉ Nat.primesLE (q - 1) := by
    intro h
    have := (Nat.mem_primesLE.mp h).1
    omega
  rw [Chebyshev.theta_eq_sum_primesLE_log, hins, Finset.sum_insert hnot,
    ← Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_log_primorial,
    Nat.floor_natCast] at hθ
  exact progression_log_cutoff (by exact_mod_cast hqmin) (by linarith)

/-- The first normalized error term is less than one tenth throughout the tail. -/
theorem exceptional_error_lt_tenth {q y : ℝ} (hq : 14369 ≤ q) (hy : 0.55 * q ≤ y) :
    1.012 * Real.exp (-(40 / (Real.sqrt q * (Real.log q) ^ 2)) * y) < 1 / 10 := by
  let t := Real.sqrt (Real.sqrt q)
  have hqpos : 0 < q := by linarith
  have hs100 : 100 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have ht10 : 10 ≤ t := Real.le_sqrt_of_sq_le (by norm_num; exact hs100)
  have htpos : 0 < t := by linarith
  have ht2 : t ^ 2 = Real.sqrt q := Real.sq_sqrt (Real.sqrt_nonneg q)
  have hlog : Real.log q = 4 * Real.log t := by
    dsimp [t]
    rw [Real.log_sqrt (Real.sqrt_nonneg q), Real.log_sqrt hqpos.le]
    ring
  have hlog10 : Real.log 10 < 2.5 := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlogt := Real.log_le_sub_one_of_pos (div_pos htpos (by norm_num : (0 : ℝ) < 10))
  rw [Real.log_div htpos.ne' (by norm_num)] at hlogt
  have hle : Real.log q ≤ t := by linarith
  have hlogpos : 0 < Real.log q := Real.log_pos (by linarith)
  have hsq := pow_le_pow_left₀ hlogpos.le hle 2
  rw [ht2] at hsq
  have hden : 0 < Real.sqrt q * (Real.log q) ^ 2 := by positivity
  have hden_le : Real.sqrt q * (Real.log q) ^ 2 ≤ q := by
    calc
      _ ≤ Real.sqrt q * Real.sqrt q := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg q)
      _ = q := by rw [← pow_two, Real.sq_sqrt hqpos.le]
  have hr : 20 ≤ (40 / (Real.sqrt q * (Real.log q) ^ 2)) * y := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hden).mpr (by linarith)
  have hsmall : Real.exp (-(40 / (Real.sqrt q * (Real.log q) ^ 2)) * y) ≤ 1 / 21 := by
    calc
      _ ≤ Real.exp (-20) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / Real.exp 20 := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.add_one_le_exp 20])
  linarith

/-- The normalized error sum in Campbell's condition (3.6) is below one. -/
theorem progression_errors_lt_one {q x : ℝ} (hq : 14369 ≤ q) (hx : 0 < x)
    (hy : 0.55 * q ≤ Real.log x)
    (hsize : 16 * 9.645908801 * (Real.log q) ^ 2 ≤ Real.log x) :
    let u := Real.sqrt (Real.log x / 9.645908801)
    let φ := q * (q - 1)
    1.012 * Real.exp (-(40 / (Real.sqrt q * (Real.log q) ^ 2)) * Real.log x)
      + 1.4579 * φ * u * Real.exp (-u) + 1.001 * φ / Real.sqrt x < 1 := by
  let u := Real.sqrt (Real.log x / 9.645908801)
  let φ := q * (q - 1)
  have hqpos : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hφ : 0 ≤ φ := mul_nonneg hqpos.le (sub_nonneg.mpr hq1)
  have hφ' : φ ≤ q ^ 2 := by dsimp [φ]; nlinarith
  have hu : 4 * Real.log q ≤ u := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 9.645908801)).mpr
    nlinarith
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hux : u ≤ 2 * Real.exp (u / 4) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u / 4 by positivity)
    nlinarith [sq_nonneg (u / 4 - 1)]
  have heq : Real.exp (-(3 * Real.log q)) = 1 / q ^ 3 := by
    have hlog3 : Real.log (q ^ 3) = 3 * Real.log q := by norm_num [Real.log_pow]
    rw [Real.exp_neg, ← hlog3, Real.exp_log (pow_pos hqpos _), one_div]
  have hmiddle : u * Real.exp (-u) ≤ 2 / q ^ 3 := by
    calc
      _ ≤ (2 * Real.exp (u / 4)) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hux (Real.exp_pos _).le
      _ = 2 * Real.exp (-(3 * u / 4)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 2 * Real.exp (-(3 * Real.log q)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = _ := by rw [heq]; ring
  have hlogq : Real.log q ≤ q / 20 + 4 := by
    have hlog10 : Real.log 10 < 2.5 := by
      rw [Real.log_ten_eq]
      linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have h := Real.log_le_sub_one_of_pos (div_pos hqpos (by norm_num : (0 : ℝ) < 100))
    rw [Real.log_div hqpos.ne' (by norm_num)] at h
    have he : Real.log 100 = 2 * Real.log 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hroot : q ^ 3 ≤ Real.sqrt x := by
    rw [← Real.exp_log (pow_pos hqpos 3), Real.log_pow,
      ← Real.exp_log (Real.sqrt_pos.mpr hx), Real.log_sqrt hx.le]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmid : 1.4579 * φ * u * Real.exp (-u) < 1 / 10 := by
    calc
      _ ≤ 1.4579 * q ^ 2 * (2 / q ^ 3) := by
        rw [mul_assoc (1.4579 * φ)]
        gcongr
      _ < _ := by
        apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
        field_simp [hqpos.ne']
        nlinarith
  have hlast : 1.001 * φ / Real.sqrt x < 1 / 10 := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr hx)).mpr
    have hq3 : q ^ 2 * q = q ^ 3 := by ring
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ q - 11 by linarith)]
  change 1.012 * Real.exp _ + 1.4579 * φ * u * Real.exp (-u) + 1.001 * φ / Real.sqrt x < 1
  linarith [exceptional_error_lt_tenth hq hy]

#print axioms progression_errors_lt_one

#print axioms exceptional_error_lt_tenth

#print axioms progression_primorial_cutoff

#print axioms progression_log_cutoff
/-- For large bases the unconditional Chebyshev bound suffices, without
an external estimate of ordinary theta. -/
theorem chebyshev_cutoff {q : ℕ} (hq : q.Prime) (hmin : 32768 ≤ q) :
    let y := Real.log (primorial (q - 1) : ℝ)
    16 * 9.645908801 * (Real.log q) ^ 2 ≤ y ∧ 0.55 * (q : ℝ) ≤ y := by
  have hm : (32768 : ℝ) ≤ q := by exact_mod_cast hmin
  have hp : (0 : ℝ) < q := by linarith
  have hr : 181 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hs := Real.sq_sqrt hp.le
  have hl : Real.log (q : ℝ) ≤ 0.058 * Real.sqrt q := by
    have h := Real.log_le_sub_one_of_pos
      (div_pos (Real.sqrt_pos.mpr hp) (by norm_num : (0 : ℝ) < 181))
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hp.le] at h
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 181 ^ 2)
      (by norm_num : (181 : ℝ) ^ 2 ≤ 2 ^ 15)
    rw [Real.log_pow, Real.log_pow] at hh
    norm_num at hh
    linarith [Real.log_two_lt_d9]
  have hθ := Chebyshev.theta_ge q
  have hins : Nat.primesLE q = insert q (Nat.primesLE (q - 1)) := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_insert]
    constructor
    · rintro ⟨hle, hp⟩
      by_cases he : p = q
      · exact Or.inl he
      · exact Or.inr ⟨by omega, hp⟩
    · rintro (rfl | ⟨hle, hp⟩)
      · exact ⟨le_rfl, hq⟩
      · exact ⟨by omega, hp⟩
  have hnot : q ∉ Nat.primesLE (q - 1) := by
    intro h
    have := (Nat.mem_primesLE.mp h).1
    omega
  rw [Chebyshev.theta_eq_sum_primesLE_log, hins, Finset.sum_insert hnot,
    ← Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_log_primorial,
    Nat.floor_natCast] at hθ
  have hu : Real.log ((q : ℝ) + 1) ≤ Real.log q + Real.log 2 := by
    rw [← Real.log_mul hp.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlower : 0.55 * (q : ℝ) ≤ Real.log (primorial (q-1) : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg q),
      mul_lt_mul_of_pos_left Real.log_two_gt_d9 hp, Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg q)]
  refine ⟨le_trans ?_ hlower, hlower⟩
  have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1 : ℝ) ≤ q)) hl 2
  nlinarith

#print axioms chebyshev_cutoff


end A394500
