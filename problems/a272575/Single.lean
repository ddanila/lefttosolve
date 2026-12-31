import OMAReductions.R_oeis_a272575_R1

/-! Two independent statement comparisons for H2 in the merged R1. -/

namespace FibonacciPowerComparison

open OMA.R_oeis_a272575_R1

def BugeaudMignotteSiksek : Prop :=
  ∀ i a b : ℕ, 2 ≤ b → a ^ b = Nat.fib i →
    Nat.fib i = 0 ∨ Nat.fib i = 1 ∨ Nat.fib i = 8 ∨ Nat.fib i = 144

theorem single (h : BugeaudMignotteSiksek) : H2 := by
  intro i a b hb _ he
  have values := h i a b hb he
  by_contra! hi
  have h13 := Nat.fib_mono (show 13 ≤ i by omega)
  norm_num at h13
  omega

def LucaPatelTwo : Prop :=
  ∀ i a b s : ℕ, 1 ≤ i → 1 ≤ a → 2 ≤ b → Nat.fib i = 2 ^ s * a ^ b →
    i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 12

theorem singleAtZero (h : LucaPatelTwo) : H2 := by
  intro i a b hb hpos he
  have hi := Nat.fib_pos.mp hpos
  have ha : 1 ≤ a := by
    by_contra! hh
    rw [show a = 0 by omega, zero_pow (by omega)] at he
    omega
  have := h i a b 0 hi ha hb (by simpa using he.symm)
  omega

#print axioms single
#print axioms singleAtZero

end FibonacciPowerComparison
