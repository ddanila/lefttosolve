import Basis
import Mathlib.Algebra.Polynomial.Monic

open Polynomial

namespace A379819

theorem falling_monic (k : ℕ) : (falling k).Monic := by
  induction k with
  | zero => simp [falling]
  | succ k ih => exact (monic_X_sub_C _).mul ih

theorem falling_natDegree (k : ℕ) : (falling k).natDegree = k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling, natDegree_mul (monic_X_sub_C _).ne_zero (falling_monic k).ne_zero,
      natDegree_X_sub_C, ih]
    omega

theorem scale_basis (k : ℕ) : C (scale k) * basis k = falling k := by
  rw [basis, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (scale_ne_zero k), C_1, one_mul]

def normalization (k : ℕ) : ℚ := ((k : ℚ) + 1) * scale k

theorem normalization_ne_zero (k : ℕ) : normalization k ≠ 0 :=
  mul_ne_zero (by positivity) (scale_ne_zero k)

/-- Candidate monic residual, with its lower-degree term chosen to cancel the
lower-degree part of the odd transform. -/
noncomputable def residualPolynomial : ℕ → ℚ[X]
  | 0 => 1
  | k + 1 => falling (k + 1) - C (scale (k + 1) / normalization k) * residualPolynomial k

theorem oddTransform_sub (F G : ℚ[X]) :
    oddTransform (F - G) = oddTransform F - oddTransform G := by
  have h := oddTransform_add (F-G) G
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem oddTransform_residual (k : ℕ) :
    oddTransform (residualPolynomial k) = C (normalization k) * basis k := by
  induction k with
  | zero =>
    rw [residualPolynomial, ← basis_zero, oddTransform_basis_zero]
    simp [normalization, scale]
  | succ k ih =>
    have hf : oddTransform (falling (k + 1)) =
        C (scale (k + 1)) * (basis k + C ((k : ℚ) + 2) * basis (k + 1)) := by
      rw [← scale_basis (k + 1), oddTransform_C_mul, oddTransform_basis_succ]
    rw [residualPolynomial, oddTransform_sub, hf, oddTransform_C_mul, ih, ← mul_assoc,
      ← map_mul, div_mul_cancel₀ _ (normalization_ne_zero k)]
    simp only [mul_add, add_sub_cancel_left, ← mul_assoc, ← map_mul, normalization, Nat.cast_succ]
    congr 2
    ring

theorem residual_natDegree_le (k : ℕ) : (residualPolynomial k).natDegree ≤ k := by
  induction k with
  | zero => simp [residualPolynomial]
  | succ k ih =>
    rw [residualPolynomial]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [falling_natDegree]
    · exact (natDegree_C_mul_le _ _).trans (ih.trans (Nat.le_succ k))

theorem residual_coeff_top (k : ℕ) : (residualPolynomial k).coeff k = 1 := by
  cases k with
  | zero => simp [residualPolynomial]
  | succ k =>
    rw [residualPolynomial, coeff_sub, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((residual_natDegree_le k).trans_lt (Nat.lt_succ_self k)),
      mul_zero, sub_zero]
    simpa only [falling_natDegree] using (falling_monic (k + 1)).coeff_natDegree

section Calibration

variable {b : ℕ → ℚ}
variable (hb : ∀ m n, b (2 ^ m * (2 * n + 1)) = ∑ j ∈ Finset.range (m + 1),
  ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * b (2 ^ j * n))

include hb in
theorem eval_residual (n k : ℕ) :
    seqEval b (2 * n + 1) (residualPolynomial k) = normalization k * entry b n k := by
  rw [seqEval_odd b hb, oddTransform_residual, ← Polynomial.smul_eq_C_mul, map_smul]
  rfl

include hb in
theorem eval_calibration (hzero : b 0 = 1) (i k : ℕ) :
    seqEval b (2 ^ (i + 1) - 1) (residualPolynomial k) =
      normalization k * (Nat.stirlingSecond (i + 1) (k + 1) : ℚ) := by
  have hpow : 0 < 2 ^ i := Nat.two_pow_pos _
  rw [show 2 ^ (i + 1) - 1 = 2 * (2 ^ i - 1) + 1 by rw [pow_succ]; omega,
    eval_residual hb, entry_stirling hb hzero]

include hb in
theorem calibration_separates (hzero : b 0 = 1) (k : ℕ) (F : ℚ[X])
    (hdeg : F.natDegree ≤ k)
    (h : ∀ i ≤ k, seqEval b (2 ^ (i + 1) - 1) F = 0) : F = 0 := by
  induction k generalizing F with
  | zero =>
    have heq : F = C (F.coeff 0) := by
      ext j
      cases j with
      | zero => simp
      | succ j => simp [coeff_eq_zero_of_natDegree_lt (show F.natDegree < j + 1 by omega)]
    have he := h 0 (by rfl)
    rw [heq, ← mul_one (C _), ← pow_zero (X : ℚ[X]), seqEval_C_mul_X_pow] at he
    have h1 := eval_calibration hb hzero 0 0
    simp [residualPolynomial, normalization, scale, Nat.stirlingSecond_self] at h1
    have h2 : seqEval b 1 1 = b 1 := by
      simpa using seqEval_C_mul_X_pow b 1 0 1
    rw [h1] at h2
    have hz : F.coeff 0 = 0 := by simpa [← h2] using he
    exact heq.trans (by rw [hz, map_zero])
  | succ k ih =>
    let G := F - C (F.coeff (k + 1)) * residualPolynomial (k + 1)
    have hd : G.natDegree ≤ k := by
      refine natDegree_le_iff_coeff_eq_zero.mpr ?_
      intro j hj
      by_cases he : j = k + 1
      · subst j
        simp [G, coeff_sub, coeff_C_mul, residual_coeff_top]
      · have hh : k + 1 < j := by omega
        simp [G, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hh),
          coeff_eq_zero_of_natDegree_lt ((residual_natDegree_le _).trans_lt hh)]
    have hg : G = 0 := by
      apply ih G hd
      intro i hi
      rw [show G = _ by rfl, map_sub, h i (by omega), ← Polynomial.smul_eq_C_mul, map_smul,
        eval_calibration hb hzero, Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp
    have hF : F = C (F.coeff (k + 1)) * residualPolynomial (k + 1) := sub_eq_zero.mp hg
    have ht := h (k + 1) (by rfl)
    rw [hF, ← Polynomial.smul_eq_C_mul, map_smul, eval_calibration hb hzero,
      Nat.stirlingSecond_self, Nat.cast_one, mul_one] at ht
    have hz : F.coeff (k + 1) = 0 :=
      (mul_eq_zero.mp ht).resolve_right (normalization_ne_zero (k + 1))
    rw [hF, hz, map_zero, zero_mul]

include hb in
theorem residual_unique (hzero : b 0 = 1) (k : ℕ) (F : ℚ[X])
    (hdeg : F.natDegree ≤ k) (htop : F.coeff k = 1)
    (hfit : ∀ i < k, seqEval b (2 ^ (i + 1) - 1) F = 0) :
    F = residualPolynomial k := by
  suffices h : F - residualPolynomial k = 0 by exact sub_eq_zero.mp h
  cases k with
  | zero =>
    ext j
    cases j with
    | zero => simp [coeff_sub, htop, residual_coeff_top]
    | succ j =>
      simp [coeff_sub, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.zero_lt_succ j)),
        coeff_eq_zero_of_natDegree_lt ((residual_natDegree_le 0).trans_lt (Nat.zero_lt_succ j))]
  | succ k =>
    apply calibration_separates hb hzero k
    · refine natDegree_le_iff_coeff_eq_zero.mpr ?_
      intro j hj
      by_cases he : j = k + 1
      · subst j
        simp [coeff_sub, htop, residual_coeff_top]
      · have hh : k + 1 < j := by omega
        simp [coeff_sub, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hh),
          coeff_eq_zero_of_natDegree_lt ((residual_natDegree_le _).trans_lt hh)]
    · intro i hi
      rw [map_sub, hfit i (by omega), eval_calibration hb hzero,
        Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp

include hb in
theorem existsUnique_residual (hzero : b 0 = 1) (k : ℕ) :
    ∃! F : ℚ[X], F.natDegree ≤ k ∧ F.coeff k = 1 ∧
      ∀ i < k, seqEval b (2 ^ (i + 1) - 1) F = 0 := by
  refine ⟨residualPolynomial k, ⟨residual_natDegree_le k, residual_coeff_top k, ?_⟩, ?_⟩
  · intro i hi
    rw [eval_calibration hb hzero, Nat.stirlingSecond_eq_zero_of_lt (by omega)]
    simp
  · intro F hF
    exact residual_unique hb hzero k F hF.1 hF.2.1 hF.2.2

include hb in
theorem residual_normalization (hzero : b 0 = 1) (k : ℕ) :
    seqEval b (2 * (2 ^ k - 1) + 1) (residualPolynomial k) = normalization k := by
  rw [eval_residual hb, entry_stirling hb hzero, Nat.stirlingSecond_self, Nat.cast_one, mul_one]

include hb in
theorem normalized_residual_eq_entry (hzero : b 0 = 1) (n k : ℕ) :
    seqEval b (2 * n + 1) (residualPolynomial k) /
      seqEval b (2 * (2 ^ k - 1) + 1) (residualPolynomial k) = entry b n k := by
  rw [residual_normalization hb hzero, eval_residual hb, mul_comm (normalization k),
    mul_div_cancel_right₀ _ (normalization_ne_zero k)]

end Calibration

end A379819
