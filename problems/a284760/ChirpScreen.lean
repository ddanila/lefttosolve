import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

namespace OMA.A284760

open Finset Polynomial

private theorem choose_two_add (i j : ℕ) :
    (i + j).choose 2 = i.choose 2 + j.choose 2 + i * j := by
  rw [Nat.add_choose_eq, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  change (∑ k ∈ range 3, i.choose k * j.choose (2 - k)) = _
  simp [sum_range_succ]
  omega

private theorem inv_pow_mul_pow_eq_one {R : Type*} [CommRing R] (u : Rˣ) (k : ℕ) :
    (↑(u⁻¹) : R) ^ k * (u : R) ^ k = 1 := by
  rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]

/-- A row of the exponent transform is a coefficient of a single
polynomial product, multiplied by an invertible factor. -/
theorem chirp_transform_coeff {R : Type*} [CommRing R] [DecidableEq R]
    (u : Rˣ) (m j : ℕ) (hj : j < m) (w : ℕ → R) :
    let a : R[X] := ∑ i ∈ range m, monomial (m - 1 - i)
      (w i * (↑(u⁻¹) : R) ^ (i.choose 2))
    let b : R[X] := ofFn (2 * m - 1) (fun i => (u : R) ^ (i.val.choose 2))
    (∑ i ∈ range m, w i * (u : R) ^ (i * j)) =
      (↑(u⁻¹) : R) ^ (j.choose 2) * (a * b).coeff (m - 1 + j) := by
  let a : R[X] := ∑ i ∈ range m, monomial (m - 1 - i)
    (w i * (↑(u⁻¹) : R) ^ (i.choose 2))
  let b : R[X] := ofFn (2 * m - 1) (fun i => (u : R) ^ (i.val.choose 2))
  change _ = _ * (a * b).coeff (m - 1 + j)
  have hc : (a * b).coeff (m - 1 + j) =
      ∑ i ∈ range m, w i * (↑(u⁻¹) : R) ^ (i.choose 2) * (u : R) ^ ((i + j).choose 2) := by
    rw [show a * b = ∑ i ∈ range m, monomial (m - 1 - i)
      (w i * (↑(u⁻¹) : R) ^ (i.choose 2)) * b by unfold a; rw [sum_mul],
      Polynomial.finsetSum_coeff]
    apply sum_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    rw [show m - 1 + j = i + j + (m - 1 - i) by omega, coeff_monomial_mul]
    rw [show b.coeff (i + j) = (u : R) ^ ((i + j).choose 2) by
      have h : i + j < 2 * m - 1 := by omega
      unfold b
      exact ofFn_coeff_eq_val_of_lt _ h]
  rw [hc, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [choose_two_add, pow_add, pow_add]
  calc
    _ = w i * ((↑(u⁻¹) : R) ^ (i.choose 2) * (u : R) ^ (i.choose 2)) *
        ((↑(u⁻¹) : R) ^ (j.choose 2) * (u : R) ^ (j.choose 2)) *
        (u : R) ^ (i * j) := by rw [inv_pow_mul_pow_eq_one, inv_pow_mul_pow_eq_one, mul_one, mul_one]
    _ = _ := by ring

end OMA.A284760
