import Mathlib.Algebra.Polynomial.Eval.Defs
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

end A379819
