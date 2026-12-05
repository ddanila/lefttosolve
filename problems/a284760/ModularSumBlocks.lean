import QuarticPairing

namespace OMA.A284760

open Finset

/-- A consecutive block of a modular power sum. -/
def modularSumBlock (modulus exponent start count : ℕ) : ℕ :=
  (∑ i ∈ range count, modularPower modulus (start + i) exponent) % modulus

theorem modularSumBlock_join (modulus exponent start n m low high total : ℕ)
    (hl : modularSumBlock modulus exponent start n = low)
    (hh : modularSumBlock modulus exponent (start + n) m = high)
    (ht : (low + high) % modulus = total) :
    modularSumBlock modulus exponent start (n + m) = total := by
  unfold modularSumBlock at *
  rw [sum_range_add]
  simp only [← Nat.add_assoc]
  rw [Nat.add_mod, hl, hh, ht]

theorem modularSumBlock_at_zero (modulus exponent count : ℕ) :
    modularSumBlock modulus exponent 0 count =
      (∑ i ∈ range count, modularPower modulus i exponent) % modulus := by
  simp only [modularSumBlock, Nat.zero_add]

end OMA.A284760
