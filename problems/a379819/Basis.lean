import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Coeff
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
  have h₃ : (basis (k + 1)).eval 1 = 0 := by
    have h (j : ℕ) : (falling (j + 1)).eval 1 = 0 := by
      induction j with
      | zero => simp [falling]
      | succ j ih => rw [falling, eval_mul, ih, mul_zero]
    simp [basis, h]
  rw [oddNumerator, h₂, h₃, map_zero, sub_zero, h₁, basis, falling, scale]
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

end A379819
