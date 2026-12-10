import Mathlib

namespace A394500

/-- A concrete polynomial bound dominated by the primorial from 40 onwards. -/
theorem explicit_primorial_bound (n : ℕ) (hn : 40 ≤ n) :
    33 * (n + 1) ^ 5 ≤ primorial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 80
    · exact (Nat.mul_le_mul_left 33 (Nat.pow_le_pow_left (by omega : n + 1 ≤ 80) 5)).trans
        ((by decide : 33 * 80 ^ 5 ≤ primorial 40).trans (primorial_mono hn))
    · let m := n / 2
      have hm : 40 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      obtain ⟨p, hp, hmp, hpt⟩ :=
        Nat.exists_prime_lt_and_le_two_mul m (by omega)
      have hpn : p ≤ n := by dsimp [m] at hpt; omega
      have hfactor : primorial m * p ∣ primorial n := by
        rw [← Nat.add_sub_of_le hmn.le, primorial_add]
        apply mul_dvd_mul_left
        apply Finset.dvd_prod_of_mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp⟩
      calc
        33 * (n + 1) ^ 5 ≤ 33 * (2 * (m + 1)) ^ 5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [m]; omega) _)
        _ = (33 * (m + 1) ^ 5) * 32 := by ring
        _ ≤ primorial m * 32 := Nat.mul_le_mul_right _ (ih m hmn hm)
        _ ≤ primorial m * p := Nat.mul_le_mul_left _ (by omega)
        _ ≤ primorial n := Nat.le_of_dvd (primorial_pos _) hfactor

theorem log_square_le_four_sqrt {q : ℝ} (hq : 0 < q) :
    Real.log (q ^ 2) ≤ 4 * Real.sqrt q := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hlog := Real.log_le_sub_one_of_pos hs
  have heq : Real.log q = 2 * Real.log (Real.sqrt q) := by
    conv_lhs => rw [← Real.sq_sqrt hq.le, Real.log_pow]
    norm_num
  rw [Real.log_pow]
  norm_num
  linarith

theorem bound_of_log_square {q p : ℕ} (hq : 0 < q)
    (hp : (p : ℝ) ≤ 2 * ((q : ℝ) ^ 2 * Real.log ((q : ℝ) ^ 2)) ^ 2) :
    p ≤ 32 * q ^ 5 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log ((q : ℝ) ^ 2) :=
    Real.log_nonneg (one_le_pow₀ hq1)
  have hmul := mul_le_mul_of_nonneg_left (log_square_le_four_sqrt hqR)
    (sq_nonneg (q : ℝ))
  have hsquare :
      ((q : ℝ) ^ 2 * Real.log ((q : ℝ) ^ 2)) ^ 2 ≤
        ((q : ℝ) ^ 2 * (4 * Real.sqrt q)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hlog) hmul _
  have hcalc : 2 * ((q : ℝ) ^ 2 * (4 * Real.sqrt q)) ^ 2 = 32 * (q : ℝ) ^ 5 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hqR.le]
    ring
  exact_mod_cast hp.trans ((mul_le_mul_of_nonneg_left hsquare (by norm_num)).trans_eq hcalc)

#print axioms explicit_primorial_bound
#print axioms bound_of_log_square

end A394500
