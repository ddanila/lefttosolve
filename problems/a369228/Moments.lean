import Mathlib

/-! Finite second-moment estimates for the single-form bound in A369228. -/
namespace OmegaMoments
open Finset

/-- Only one-sided counts are needed, with unit errors for each prime
and pair. The weight of prime p is 1/p in the intended application. -/
theorem variance (P : Finset ℕ) (N : ℕ) (w : ℕ → ℝ) (I : ℕ → ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (one : ∀ p ∈ P, (N:ℝ)*w p - 1 ≤ ∑ t ∈ range N, I p t)
    (two : ∀ p ∈ P, ∀ q ∈ P,
      ∑ t ∈ range N, I p t * I q t ≤
        (N:ℝ)*w p*w q + 1 + if p = q then (N:ℝ)*w p else 0)
    (size : (P.card:ℝ)^2 ≤ N)
    (small : 2 * P.card * (∑ p ∈ P, w p) ≤ (N:ℝ)) :
    ∑ t ∈ range N, ((∑ p ∈ P, I p t) - ∑ p ∈ P, w p)^2 ≤
      (N:ℝ)*((∑ p ∈ P, w p) + 2) := by
  let X := fun t => ∑ p ∈ P, I p t
  let m := ∑ p ∈ P, w p
  have hm : 0 ≤ m := sum_nonneg hw
  have low : (N:ℝ)*m - P.card ≤ ∑ t ∈ range N, X t := by
    unfold X
    rw [sum_comm]
    simpa [sum_sub_distrib, ← mul_sum, m] using sum_le_sum one
  have high : ∑ t ∈ range N, X t ^ 2 ≤ (N:ℝ)*m*m + P.card^2 + N*m := by
    calc
      _ = ∑ p ∈ P, ∑ q ∈ P, ∑ t ∈ range N, I p t * I q t := by
        simp only [X, pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [sum_comm]
        simp only [mul_comm]
      _ ≤ _ := sum_le_sum fun p hp => sum_le_sum (two p hp)
      _ = _ := by
        simp [sum_add_distrib, ← mul_sum, ← sum_mul, m, pow_two]
  change ∑ t ∈ range N, (X t - m)^2 ≤ _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← sum_mul, ← mul_sum]
  change _ ≤ (N:ℝ)*(m+2)
  change 2 * (P.card:ℝ) * m ≤ N at small
  nlinarith only [high, size, small, mul_le_mul_of_nonneg_right low hm]

/-- Convert the variance estimate into the desired absolute moment.
The last assumption pays for repeated factors, large primes and centering. -/
theorem absolute (N : ℕ) (X Y : ℕ → ℝ) (m L : ℝ) (pos : 0 < L)
    (var : ∑ t ∈ range N, (X t - m)^2 ≤ (N:ℝ)*(m+2))
    (center : m+2 ≤ 2*L)
    (cost : ∑ t ∈ range N, (|Y t - X t| + |m-L|) ≤
      (N:ℝ)*Real.sqrt L / 2) :
    ∑ t ∈ range N, |Y t - L| ≤ (N:ℝ)*(2*(1+Real.sqrt L)) := by
  have root := Real.sqrt_pos.mpr pos
  have aux : ∀ t ∈ range N, 2 * Real.sqrt L * |X t - m| ≤ (X t - m)^2 + L := by
    intro t _
    nlinarith only [sq_nonneg (|X t - m| - Real.sqrt L),
      sq_abs (X t - m), Real.sq_sqrt pos.le]
  have b := sum_le_sum aux
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at b
  have est : ∑ t ∈ range N, |X t - m| ≤ 3 * (N:ℝ) * Real.sqrt L / 2 := by
    apply le_of_mul_le_mul_left _ root
    nlinarith only [b, var, mul_le_mul_of_nonneg_left center (Nat.cast_nonneg N),
      congrArg (fun z : ℝ => (N:ℝ)*z) (Real.sq_sqrt pos.le)]
  calc
    _ ≤ ∑ t ∈ range N, (|X t - m| + (|Y t - X t| + |m-L|)) := by
      apply sum_le_sum
      intro t _
      linarith [abs_sub_le (Y t) (X t) L, abs_sub_le (X t) m L]
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith [Nat.cast_nonneg (α := ℝ) N]

#print axioms variance
#print axioms absolute
end OmegaMoments
