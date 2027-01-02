import Solution
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Translate Tariolle's theorem to the edge of OEIS A082871. -/

namespace FactorialSquares

def Edge : Prop := ∀ y : ℕ, IsSquare (1+y.factorial) → y=4 ∨ y=5 ∨ y=7

theorem edge : Edge := by
  intro y h
  obtain ⟨m, hm⟩ := h
  have hh : y ∈ {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2} :=
    ⟨m, by rw [Nat.add_comm, hm, sq]⟩
  rw [Erdos398.erdos_398] at hh
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hh

#print axioms edge
end FactorialSquares
