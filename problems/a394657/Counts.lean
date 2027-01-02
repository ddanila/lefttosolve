import Verified

namespace PairDigits
open SmoothJumps

theorem on_interval {n : ℕ} (lo : 10300 < n) (hi : n ≤ 20600) :
    (107 ≤ pairs 65536 (bit chain) (2*n) ↔ n ≠ 11021 ∧ n ≠ 11024) ∧
    (869 ≤ pairs 65536 (bit chain) (2*n) ↔ n = 19635) := by
  obtain ⟨hl, hh, _⟩ := verified
  have h := in_query lo hi
  have aux {a b : ℕ} (e : a &&& query = b) : a.testBit (index n) = b.testBit (index n) := by
    rw [← e, Nat.testBit_and, h, Bool.and_true]
  constructor
  · rw [← hit (by decide : 0 < 107) (by decide) hi, aux hl, clear_bit, h, missed, ne_eq,
      Nat.testBit_or, Bool.or_eq_true, single, single]
    exact (and_iff_right rfl).trans not_or
  · rw [← hit (by decide : 0 < 869) (by decide) hi, aux hh, single]

theorem single_digit {n : ℕ} (hn : n ≤ 20600) :
    digit (2^17) square (2*n) = pairs 65536 (bit chain) (2*n) :=
  square_digit 17 16 chain (2*n) (by decide) (by omega)

theorem low_cases :
    pairs 65536 (bit chain) (2*11021) = 106 ∧ pairs 65536 (bit chain) (2*11024) = 106 ∧
    pairs 65536 (bit chain) (2*19635) = 870 := by
  rw [← single_digit (by decide : 11021 ≤ 20600), ← single_digit (by decide : 11024 ≤ 20600),
    ← single_digit (by decide : 19635 ≤ 20600)]
  exact verified.2.2

theorem bound_and_equality (n : ℕ) (lo : 10300 < n) (hi : n ≤ 20600) :
    53 ≤ count n ∧ count n ≤ 435 ∧
    (count n = 53 ↔ n = 11021 ∨ n = 11024) ∧ (count n = 435 ↔ n = 19635) := by
  have he := exact_count n hi
  have hu : bit chain n * bit chain n ≤ 1 :=
    (Nat.mul_le_mul (bit_le _ _) (bit_le _ _)).trans (by decide)
  obtain ⟨h1, h2⟩ := on_interval lo hi
  obtain ⟨p, q, r⟩ := low_cases
  by_cases a : n = 11021
  · subst n
    omega
  by_cases b : n = 11024
  · subst n
    omega
  by_cases c : n = 19635
  · subst n
    omega
  omega

end PairDigits
