import Mathlib

/-!
Comparison for Erdős 848, @Deldor14's second reduction, step H2.
Source for the hypothesis below is the theorem erdos848_formalConjectures.
https://github.com/MacchaCat/erdos848/blob/99b8d9bf40fdd090a2a117328c5707ca21ec748e/Erdos848/Erdos848/Final.lean#L35-L39
The set bound is an input. Only its application to the endpoints is checked here.
-/

namespace Erdos848Check

open Finset

def Bound : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ range N →
    (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) →
    A.card ≤ ((range N).filter (fun n => n % 25 = 7)).card

/-- At the strict endpoint the element 25k+7 itself is excluded. -/
theorem count (k : ℕ) :
    ((range (25 * k + 7)).filter (fun n => n % 25 = 7)).card = k := by
  let f := fun i : ℕ => 25 * i + 7
  have eq : ((range (25 * k + 7)).filter (fun n => n % 25 = 7)) =
      (range k).image f := by
    ext a
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h, r⟩
      exact ⟨a / 25, by omega, by
        unfold f
        omega⟩
    · rintro ⟨i, hi, rfl⟩
      unfold f
      omega
  rw [eq, card_image_of_injective]
  · exact card_range _
  · intro a b h
    unfold f at h
    omega

def H2 : Prop := ∀ k : ℕ, 20007 < 25*k+7 → 25*k+7 < 2^4651 →
  ∀ B : Finset ℕ, B ⊆ Finset.range (25*k+7) → B.card = k+1 →
    (∃ a ∈ B, a % 25 ≠ 7) → (∃ b ∈ B, b % 25 ≠ 18) →
    ∃ a ∈ B, ∃ b ∈ B, Squarefree (a*b+1)

theorem endpoints (bound : Bound) : H2 := by
  intro k _ _ B sub size _ _
  by_contra! h
  have le := bound _ B sub h
  rw [count, size] at le
  exact Nat.not_succ_le_self k le

/- The first k allowed by the lower cutoff is 801. -/
example : 25 * 800 + 7 = 20007 ∧ 25 * 801 + 7 = 20032 := by decide
example (m : ℕ) (large : 15 ≤ m) : 20032 < (2 : ℕ)^m := by
  exact lt_of_lt_of_le (by decide : 20032 < (2 : ℕ)^15)
    (Nat.pow_le_pow_right (by decide : 0 < 2) large)

example : 15 ≤ (4651 : ℕ) := by decide

end Erdos848Check
#print axioms Erdos848Check.count
#print axioms Erdos848Check.endpoints
