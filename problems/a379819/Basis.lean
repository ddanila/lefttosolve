import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Polynomial

namespace A379819

noncomputable def falling : ℕ → ℚ[X]
  | 0 => 1
  | k + 1 => (X - C ((k : ℚ) + 1)) * falling k

theorem falling_shift (k : ℕ) :
    (falling (k + 1)).comp (X + 1) = X * falling k := by
  induction k with
  | zero => simp [falling, sub_eq_add_neg]
  | succ k ih =>
    rw [falling, mul_comp, sub_comp, X_comp, C_comp, ih, falling]
    simp only [Nat.cast_succ, map_add, map_one]
    ring

def scale : ℕ → ℚ
  | 0 => 1
  | k + 1 => (((k : ℚ) + 1) * ((k : ℚ) + 2) + 1) * scale k

theorem scale_ne_zero (k : ℕ) : scale k ≠ 0 := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [scale]
    exact mul_ne_zero (by positivity) ih

noncomputable def basis (k : ℕ) : ℚ[X] :=
  C (scale k)⁻¹ * falling k

theorem basis_zero : basis 0 = 1 := by
  simp [basis, scale, falling]

private theorem step_factor (k : ℕ) :
    ((k : ℚ) + 1) * ((k : ℚ) + 2) + 1 ≠ 0 := by positivity

theorem basis_mul_X (k : ℕ) :
    X * basis k = C ((k : ℚ) + 1) * basis k +
      C (((k : ℚ) + 1) * ((k : ℚ) + 2) + 1) * basis (k + 1) := by
  let d : ℚ := ((k : ℚ) + 1) * ((k : ℚ) + 2) + 1
  change _ = _ + C d * basis (k + 1)
  have hd : d ≠ 0 := step_factor k
  have h : d * (d * scale k)⁻¹ = (scale k)⁻¹ := by
    rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hd, mul_one]
  have hf : C d * C ((d * scale k)⁻¹) = C ((scale k)⁻¹) := by
    rw [← map_mul, h]
  simp only [basis, falling, scale]
  change _ = _ + C d * (C ((d * scale k)⁻¹) *
    ((X - C ((k : ℚ) + 1)) * falling k))
  rw [← mul_assoc (C d), hf]
  ring

/-- The odd-index transition multiplied by `X`, so its definition needs no division. -/
noncomputable def oddNumerator (F : ℚ[X]) : ℚ[X] :=
  (X^2 + X + 1) * F.comp (X + 1) - C (F.eval 1) - X^2 * F

theorem oddNumerator_basis_zero : oddNumerator (basis 0) = X * basis 0 := by
  simp [oddNumerator, basis_zero]

theorem basis_eval_one_succ (k : ℕ) : (basis (k + 1)).eval 1 = 0 := by
  have h (j : ℕ) : (falling (j + 1)).eval 1 = 0 := by
    induction j with
    | zero => simp [falling]
    | succ j ih => rw [falling, eval_mul, ih, mul_zero]
  simp [basis, h]

theorem oddNumerator_basis_succ (k : ℕ) :
    oddNumerator (basis (k + 1)) =
      X * (basis k + C ((k : ℚ) + 2) * basis (k + 1)) := by
  let d : ℚ := ((k : ℚ) + 1) * ((k : ℚ) + 2) + 1
  have hd : d ≠ 0 := step_factor k
  have h₁ : basis k = C d * C ((d * scale k)⁻¹) * falling k := by
    rw [← map_mul, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hd, mul_one, basis]
  have h₂ : (basis (k + 1)).comp (X + 1) =
      C ((d * scale k)⁻¹) * (X * falling k) := by
    rw [basis, mul_comp, C_comp, falling_shift, scale]
  rw [oddNumerator, h₂, basis_eval_one_succ, map_zero, sub_zero, h₁, basis, falling, scale]
  change _ = X * (C d * C ((d * scale k)⁻¹) * falling k +
    C ((k : ℚ) + 2) * (C ((d * scale k)⁻¹) * ((X - C ((k : ℚ) + 1)) * falling k)))
  dsimp [d]
  simp only [map_add, map_mul, map_one, map_ofNat]
  ring

noncomputable def oddTransform (F : ℚ[X]) : ℚ[X] :=
  (oddNumerator F).divX

theorem oddTransform_spec (F : ℚ[X]) : X * oddTransform F = oddNumerator F := by
  have h : (oddNumerator F).coeff 0 = 0 := by
    have hc : (F.comp (X + 1)).eval 0 = F.eval 1 := by
      rw [eval_comp]
      simp
    rw [← coeff_zero_eq_eval_zero] at hc
    simp [oddNumerator, hc]
  simpa [oddTransform, h] using X_mul_divX_add (oddNumerator F)

theorem oddTransform_basis_zero : oddTransform (basis 0) = basis 0 := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℚ))
  rw [oddTransform_spec, oddNumerator_basis_zero]

theorem oddTransform_basis_succ (k : ℕ) :
    oddTransform (basis (k + 1)) = basis k + C ((k : ℚ) + 2) * basis (k + 1) := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℚ))
  rw [oddTransform_spec, oddNumerator_basis_succ]

theorem oddTransform_add (F G : ℚ[X]) :
    oddTransform (F + G) = oddTransform F + oddTransform G := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℚ))
  rw [mul_add, oddTransform_spec, oddTransform_spec, oddTransform_spec]
  simp only [oddNumerator, add_comp, eval_add, map_add]
  ring

theorem oddTransform_C_mul (a : ℚ) (F : ℚ[X]) :
    oddTransform (C a * F) = C a * oddTransform F := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℚ))
  rw [mul_left_comm X, oddTransform_spec, oddTransform_spec]
  simp only [oddNumerator, mul_comp, C_comp, eval_mul, eval_C, map_mul]
  ring

private theorem oddNumerator_X_pow (m : ℕ) :
    oddNumerator (X ^ m) =
      (X + 1) ^ (m + 2) - 1 - X ^ (m + 2) - X * (X + 1) ^ m := by
  simp only [oddNumerator, pow_comp, X_comp, eval_pow, eval_X, one_pow, C_1, pow_add]
  ring

private theorem oddTransform_coeff (m j : ℕ) :
    (oddTransform (X ^ m)).coeff j =
      (Nat.choose (m + 2) (j + 1) : ℚ) -
        (if j = m + 1 then 1 else 0) - (Nat.choose m j : ℚ) := by
  rw [oddTransform, coeff_divX, oddNumerator_X_pow]
  simp [coeff_sub, coeff_X_add_one_pow, coeff_X_mul, coeff_one, coeff_X_pow]

theorem oddTransform_X_pow (m : ℕ) :
    oddTransform (X ^ m) = ∑ j ∈ Finset.range (m + 1),
      C ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * X ^ j := by
  ext j
  rw [oddTransform_coeff, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hj : j < m + 1
  · have hne : j ≠ m + 1 := by omega
    simp [hj, hne]
  · have hb : Nat.choose m j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    by_cases he : j = m + 1
    · subst j
      simp
    · have ha : Nat.choose (m + 2) (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hj, hb, he, ha]

/-- The linear functional sending `X^j` to the sequence at `2^j * n`. -/
noncomputable def seqEval (b : ℕ → ℚ) (n : ℕ) : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun j =>
    { toFun := fun a => a * b (2 ^ j * n)
      map_add' := fun a c => add_mul a c _
      map_smul' := by
        intro a c
        simp [smul_eq_mul, mul_assoc] }

theorem seqEval_C_mul_X_pow (b : ℕ → ℚ) (n m : ℕ) (a : ℚ) :
    seqEval b n (C a * X ^ m) = a * b (2 ^ m * n) := by
  rw [C_mul_X_pow_eq_monomial]
  change (monomial m a).sum (fun j x => x * b (2 ^ j * n)) = _
  rw [sum_monomial_index]
  simp

private theorem seqEval_C_mul (b : ℕ → ℚ) (n : ℕ) (a : ℚ) (F : ℚ[X]) :
    seqEval b n (C a * F) = a * seqEval b n F := by
  rw [← Polynomial.smul_eq_C_mul, map_smul]
  rfl

theorem seqEval_even (b : ℕ → ℚ) (n : ℕ) (F : ℚ[X]) :
    seqEval b (2 * n) F = seqEval b n (X * F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [mul_add, map_add, hF, hG]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, seqEval_C_mul_X_pow,
      show X * (C a * X ^ m) = C a * X ^ (m + 1) by rw [pow_succ]; ring,
      seqEval_C_mul_X_pow]
    rw [pow_succ, mul_assoc]

theorem seqEval_odd (b : ℕ → ℚ)
    (hb : ∀ m n, b (2 ^ m * (2 * n + 1)) = ∑ j ∈ Finset.range (m + 1),
      ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * b (2 ^ j * n))
    (n : ℕ) (F : ℚ[X]) :
    seqEval b (2 * n + 1) F = seqEval b n (oddTransform F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [oddTransform_add, map_add, hF, hG]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, seqEval_C_mul_X_pow, oddTransform_C_mul,
      seqEval_C_mul, oddTransform_X_pow, map_sum, hb]
    simp only [seqEval_C_mul_X_pow]

noncomputable def entry (b : ℕ → ℚ) (n k : ℕ) : ℚ :=
  seqEval b n (basis k)

theorem seqEval_zero (b : ℕ → ℚ) (F : ℚ[X]) :
    seqEval b 0 F = b 0 * F.eval 1 := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [map_add, eval_add, mul_add, hF, hG]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, seqEval_C_mul_X_pow]
    simp only [Nat.mul_zero, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    exact mul_comm _ _

theorem entry_zero (b : ℕ → ℚ) (k : ℕ) :
    entry b 0 k = if k = 0 then b 0 else 0 := by
  rw [entry, seqEval_zero]
  cases k with
  | zero => simp [basis_zero]
  | succ k => simp [basis_eval_one_succ]

theorem entry_even (b : ℕ → ℚ) (n k : ℕ) :
    entry b (2 * n) k = ((k : ℚ) + 1) * entry b n k +
      (((k : ℚ) + 1) * ((k : ℚ) + 2) + 1) * entry b n (k + 1) := by
  unfold entry
  rw [seqEval_even, basis_mul_X, map_add, seqEval_C_mul, seqEval_C_mul]

section Odd

variable {b : ℕ → ℚ}
variable (hb : ∀ m n, b (2 ^ m * (2 * n + 1)) = ∑ j ∈ Finset.range (m + 1),
  ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * b (2 ^ j * n))

include hb in
theorem entry_odd_zero (n : ℕ) : entry b (2 * n + 1) 0 = entry b n 0 := by
  unfold entry
  rw [seqEval_odd b hb, oddTransform_basis_zero]

include hb in
theorem entry_odd_succ (n k : ℕ) :
    entry b (2 * n + 1) (k + 1) = entry b n k + ((k : ℚ) + 2) * entry b n (k + 1) := by
  unfold entry
  rw [seqEval_odd b hb, oddTransform_basis_succ, map_add, seqEval_C_mul]

include hb in
theorem entry_stirling (hzero : b 0 = 1) (n k : ℕ) :
    entry b (2 ^ n - 1) k = Nat.stirlingSecond (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, Nat.sub_self, entry_zero, hzero]
    cases k with
    | zero => simp [Nat.stirlingSecond_self]
    | succ k => simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    have hpow : 0 < 2 ^ n := Nat.two_pow_pos _
    rw [show 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 by rw [pow_succ]; omega]
    cases k with
    | zero => rw [entry_odd_zero hb, ih, Nat.stirlingSecond_one_right,
        Nat.stirlingSecond_one_right]
    | succ k =>
      rw [entry_odd_succ hb, ih, ih, Nat.stirlingSecond_succ_succ (n + 1) (k + 1)]
      push_cast
      ring

end Odd

end A379819
