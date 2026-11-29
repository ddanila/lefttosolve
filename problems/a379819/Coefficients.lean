import Interpolation

open Polynomial

namespace A379819

/-- The coefficients are indexed from zero, corresponding to the source's
indices `j = 1, …, k` with the exponent `j - 1`. -/
def Fits (b : ℕ → ℚ) (k : ℕ) (r : Fin k → ℚ) : Prop :=
  ∀ i : Fin k, b (2 ^ k * (2 ^ (i.val + 1) - 1)) =
    ∑ j : Fin k, r j * b (2 ^ j.val * (2 ^ (i.val + 1) - 1))

def residualValue (b : ℕ → ℚ) (k : ℕ) (r : Fin k → ℚ) (n : ℕ) : ℚ :=
  b (2 ^ k * (2 * n + 1)) - ∑ j : Fin k, r j * b (2 ^ j.val * (2 * n + 1))

noncomputable def fromCoefficients (k : ℕ) (r : Fin k → ℚ) : ℚ[X] :=
  X ^ k - ∑ j : Fin k, C (r j) * X ^ j.val

theorem eval_fromCoefficients (b : ℕ → ℚ) (x k : ℕ) (r : Fin k → ℚ) :
    seqEval b x (fromCoefficients k r) =
      b (2 ^ k * x) - ∑ j : Fin k, r j * b (2 ^ j.val * x) := by
  rw [fromCoefficients, map_sub, map_sum]
  have hp : seqEval b x (X ^ k) = b (2 ^ k * x) := by
    simpa using seqEval_C_mul_X_pow b x k 1
  simp only [hp, seqEval_C_mul_X_pow]

theorem coeff_fromCoefficients (k : ℕ) (r : Fin k → ℚ) (j : ℕ) :
    (fromCoefficients k r).coeff j = if h : j < k then -r ⟨j, h⟩ else if j = k then 1 else 0 := by
  classical
  simp only [fromCoefficients, coeff_sub, coeff_X_pow, finsetSum_coeff,
    coeff_C_mul, mul_ite, mul_one, mul_zero]
  by_cases hj : j < k
  · let i : Fin k := ⟨j, hj⟩
    have hs : (∑ x : Fin k, if j = x.val then r x else 0) = r i := by
      rw [Finset.sum_eq_single i]
      · simp [i]
      · intro x _ hx
        have hne : j ≠ x.val := fun he => hx (Fin.ext he.symm)
        simp [hne]
      · simp
    rw [hs, dif_pos hj, if_neg (by omega : j ≠ k), zero_sub]
  · have he (x : Fin k) : j ≠ x.val := by have := x.isLt; omega
    simp [hj, he]

theorem fromCoefficients_natDegree_le (k : ℕ) (r : Fin k → ℚ) :
    (fromCoefficients k r).natDegree ≤ k := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  simp [coeff_fromCoefficients, show ¬j < k by omega, show j ≠ k by omega]

theorem fromCoefficients_fit {b : ℕ → ℚ} {k : ℕ} {r : Fin k → ℚ}
    (hr : Fits b k r) : ∀ i < k, seqEval b (2 ^ (i + 1) - 1) (fromCoefficients k r) = 0 := by
  intro i hi
  rw [eval_fromCoefficients]
  exact sub_eq_zero.mpr (hr ⟨i, hi⟩)

section Calibration

variable {b : ℕ → ℚ}
variable (hb : ∀ m n, b (2 ^ m * (2 * n + 1)) = ∑ j ∈ Finset.range (m + 1),
  ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * b (2 ^ j * n))

include hb in
theorem fitted_polynomial (hzero : b 0 = 1) {k : ℕ} {r : Fin k → ℚ}
    (hr : Fits b k r) : fromCoefficients k r = residualPolynomial k :=
  residual_unique hb hzero k _ (fromCoefficients_natDegree_le k r)
    (by simp [coeff_fromCoefficients]) (fromCoefficients_fit hr)

include hb in
theorem existsUnique_coefficients (hzero : b 0 = 1) (k : ℕ) :
    ∃! r : Fin k → ℚ, Fits b k r := by
  let r : Fin k → ℚ := fun j => -(residualPolynomial k).coeff j.val
  have he : fromCoefficients k r = residualPolynomial k := by
    ext j
    rw [coeff_fromCoefficients]
    by_cases hj : j < k
    · simp [hj, r]
    · by_cases hjk : j = k
      · subst j
        simp [residual_coeff_top]
      · simp [hj, hjk, coeff_eq_zero_of_natDegree_lt
          ((residual_natDegree_le k).trans_lt (show k < j by omega))]
  refine ⟨r, ?_, ?_⟩
  · intro i
    have h := eval_calibration hb hzero i.val k
    rw [← he, eval_fromCoefficients, Nat.stirlingSecond_eq_zero_of_lt (by
      have := i.isLt
      omega), Nat.cast_zero, mul_zero] at h
    exact sub_eq_zero.mp h
  · intro other hother
    funext i
    have h := congrArg (fun p : ℚ[X] => p.coeff i.val) (fitted_polynomial hb hzero hother)
    simpa [coeff_fromCoefficients, i.isLt, r, neg_eq_iff_eq_neg] using h

include hb in
theorem residualValue_eq (hzero : b 0 = 1) {k : ℕ} {r : Fin k → ℚ} (hr : Fits b k r)
    (n : ℕ) : residualValue b k r n = normalization k * entry b n k := by
  rw [← eval_residual hb, ← fitted_polynomial hb hzero hr, eval_fromCoefficients]
  rfl

end Calibration

end A379819
