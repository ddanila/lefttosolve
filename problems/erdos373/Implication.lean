/-
The definition of S comes from Formal Conjectures, Erdős 373, lines 36–38.
Copyright 2025 The Formal Conjectures Authors. Apache License 2.0.
The statement H2 is from @bigdegenenergy's second reduction on Left to Solve.
The two inputs are statements proved in Rahil Banthia's Solution.lean.
-/
import Mathlib
open scoped Nat

namespace Erdos373

abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

end Erdos373

namespace HickersonCheck

def H2 : Prop :=
  ∀ (n : ℕ) (l : List ℕ), 16 < n → ¬Nat.Prime n → ¬Nat.Prime (n - 1) →
    (n, l) ∉ Erdos373.S

open Erdos373

theorem fromMax (h : (16, [14, 5, 2]) ∈ S ∧ ∀ s ∈ S, s.fst ≤ 16) : H2 := by
  intro n l hn _ _ hs
  exact (Nat.not_le.mpr hn) (h.2 (n, l) hs)

theorem fromList
    (h : S = {(9, [7, 3, 3, 2]), (10, [7, 6]), (10, [7, 5, 3]), (16, [14, 5, 2])}) :
    H2 := by
  intro n l hn _ _ hs
  simp only [h, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hs
  rcases hs with h' | h' | h' | h' <;> omega

theorem boundary : (16, [14, 5, 2]) ∈ S := by decide +kernel

theorem firstCase :
    16 < (21 : ℕ) ∧ ¬Nat.Prime 21 ∧ ¬Nat.Prime (21 - 1) ∧
      ∀ n : ℕ, n < 21 → 16 < n → Nat.Prime n ∨ Nat.Prime (n - 1) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro n h h'
  interval_cases n <;> decide

end HickersonCheck

#print axioms HickersonCheck.fromMax
#print axioms HickersonCheck.fromList
#print axioms HickersonCheck.boundary
#print axioms HickersonCheck.firstCase
