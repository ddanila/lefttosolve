import Hanson
import Mathlib.NumberTheory.Primorial

/-! A sharp starting point for the uniform factorial comparison. -/

namespace FactorialGap

lemma next (n : ℕ) :
    primorial (n+1) = if (n+1).Prime then primorial n * (n+1) else primorial n :=
  A109095H1Port.primorial_succ n

def test : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | l+1, n, p, f =>
    let q := if (n+1).Prime then p * (n+1) else p
    let g := (n+1) * f
    decide (n+1 < 259 ∨ 10^100 * q^4 < g) && test l (n+1) q g

lemma sound (l n : ℕ) (h : test l n (primorial n) n.factorial = true) :
    ∀ i, n < i → i ≤ n + l → 259 ≤ i → 10^100 * primorial i ^ 4 < i.factorial := by
  induction l generalizing n with
  | zero => intro i hi hl; omega
  | succ l ih =>
    rw [test, ← next, ← Nat.factorial_succ, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi hl he
    rcases eq_or_lt_of_le (show n+1 ≤ i by omega) with rfl | hi'
    · exact h.1.resolve_left (by omega)
    · exact ih (n+1) h.2 i hi' (by omega) he

set_option maxRecDepth 7000 in
lemma initial (n : ℕ) (h : 259 ≤ n) (hu : n < 512) :
    10^100 * primorial n ^ 4 < n.factorial := by
  have ht : test 511 0 1 1 = true := by decide +kernel
  exact sound 511 0 (by rw [primorial_zero]; exact ht) n (by omega) (by omega) h

set_option maxRecDepth 7000 in
lemma fail258 : (258 : ℕ).factorial ≤ 10^100 * primorial 258 ^ 4 := by
  decide +kernel

-- Adapted from @billylubanski's growth lemma in the A082871 reduction.
set_option maxRecDepth 7000 in
lemma growth {n : ℕ} (hn : 512 ≤ n) : 10^100 * (3^n)^4 < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ 3 n, mul_pow, ← mul_assoc]
    calc
      _ < n.factorial * 3^4 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ n.factorial * (n+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _

theorem sharp (N : ℕ) :
    (∀ n : ℕ, N ≤ n → 10^100 * primorial n ^ 4 < n.factorial) ↔ 259 ≤ N := by
  constructor
  · intro h
    by_contra! hN
    exact (h 258 (by omega)).not_ge fail258
  · intro hN n h
    by_cases h' : n < 512
    · exact initial n (by omega) h'
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show primorial n ≤ 3^n from A109095H1Port.primorial_le_three_pow n) 4))
      (growth (by omega))

end FactorialGap

#print axioms FactorialGap.sharp
