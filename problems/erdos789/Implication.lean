/-
Erdős 789, R2.H2. The two definitions are from Formal Conjectures,
FormalConjectures/ErdosProblems/789.lean, lines 56–63.
Copyright 2026 The Formal Conjectures Authors. Apache License 2.0.
The integer condition comes from @dogaozden’s reduction R2.
Elias's published negation or stronger little-o bound is an explicit hypothesis.
-/
import Mathlib

open Filter Asymptotics
open scoped Finset

namespace Erdos789

def IsSubsetSumSeparatingCard (n m : ℕ) : Prop :=
  ∀ A : Finset ℤ, #A = n → ∃ B : Finset ℤ, B ⊆ A ∧ m ≤ #B ∧
    (∀ᵉ (T ⊆ B) (S ⊆ B), S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → #T = #S)

/-- The subset sum threshold $h(n)$, for each positive $n$, is the maximal separating
cardinality of subset sums for $n$. -/
noncomputable def subsetSumThreshold (n : ℕ): ℕ :=
  sSup { m | IsSubsetSumSeparatingCard n m }

end Erdos789

namespace E789Check

def H2 : Prop :=
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n ≥ N,
    Erdos789.subsetSumThreshold n ^ 2 ≤ C ^ 2 * n ∧ n ≤ C ^ 2 * Erdos789.subsetSumThreshold n ^ 2

def publishedNegation : Prop :=
  ¬ ((fun n ↦ (Erdos789.subsetSumThreshold n : ℝ)) =Θ[atTop] fun n ↦ √n)

theorem refute : publishedNegation → ¬ H2 := by
  rintro hneg ⟨C,N,_,hb⟩
  apply hneg
  constructor
  · refine (isBigO_iff).mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hu : (Erdos789.subsetSumThreshold n : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 * n := by
      exact_mod_cast (hb n hn).1
    have hu' := Real.sqrt_le_sqrt hu
    rwa [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _)] at hu'
  · refine (isBigO_iff).mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hl : (n : ℝ) ≤ ((C : ℝ) * Erdos789.subsetSumThreshold n)^2 := by
      rw [mul_pow]
      exact_mod_cast (hb n hn).2
    simpa only [Real.sqrt_sq (show (0 : ℝ) ≤ C * (Erdos789.subsetSumThreshold n : ℝ) by
      positivity)] using Real.sqrt_le_sqrt hl

theorem fromLittleO
    (ho : (fun n ↦ (Erdos789.subsetSumThreshold n : ℝ)) =o[atTop] fun n ↦ √n) : ¬ H2 := by
  apply refute
  intro ht
  have hh : (fun n : ℕ ↦ Real.sqrt n) =o[atTop] fun n ↦ Real.sqrt n :=
    ht.2.trans_isLittleO ho
  have hp : ∀ᶠ n : ℕ in atTop, 0 < ‖Real.sqrt n‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    positivity
  obtain ⟨n, hn⟩ := (hh.eventuallyLT_norm_of_eventually_pos hp).exists
  exact (lt_irrefl _) hn

end E789Check
#print axioms E789Check.refute
#print axioms E789Check.fromLittleO
