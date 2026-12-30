import Mathlib

/-!
OEIS A088060 on Left to Solve, originally stated by @max-otc.
Two comparisons with Kevinzhou123160's published finiteness theorems.
We count indices, so the two occurrences of 1 are distinct.
-/

namespace FibIndexCheck

def contributing : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ ∃ k : ℕ, Nat.fib m < Nat.fib k ∧ IsSquare (Nat.fib m + Nat.fib k)}

def pairs : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | IsSquare (Nat.fib p.1 + Nat.fib p.2)}

theorem via_pairs (h : pairs.Finite) : contributing.Finite := by
  apply (h.image Prod.fst).subset
  rintro m ⟨_, k, _, hs⟩
  exact ⟨(m, k), hs, rfl⟩

theorem via_bound
    (h : ∃ B : ℕ, ∀ m k y : ℕ, 1 ≤ m → m < k → Nat.fib m + Nat.fib k = y^2 → k ≤ B) :
    contributing.Finite := by
  obtain ⟨B, hB⟩ := h
  refine (Set.finite_Iic B).subset ?_
  rintro m ⟨hm, k, hk, hs⟩
  have hmk : m < k := lt_of_not_ge fun h => hk.not_ge (Nat.fib_mono h)
  obtain ⟨y, hy⟩ := IsSquare.exists_sq _ hs
  exact hmk.le.trans (hB m k y hm hmk hy)

theorem duplicate_indices : 1 ∈ contributing ∧ 2 ∈ contributing := by
  constructor
  · exact ⟨by decide, 4, by decide, 2, by decide⟩
  · exact ⟨by decide, 4, by decide, 2, by decide⟩

#print axioms via_pairs
#print axioms via_bound
#print axioms duplicate_indices

end FibIndexCheck
