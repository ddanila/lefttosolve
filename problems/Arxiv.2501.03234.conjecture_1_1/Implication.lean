import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS
import OMAReductions.R_theta_sum_odd_part_positive_for_every_modulus_R1

/-! Match Conjecture 1.1 at the exact published ranges, and compare
    two encodings of the theta sum on all natural inputs. -/

namespace ThetaPrimeCatalog

open Finset
open OMA.R_theta_sum_odd_part_positive_for_every_modulus_R1

theorem floorSum (k : ℕ) :
    Arxiv.«2501.03234».S k =
      ∑ h ∈ Ico 1 k, OMA.S_theta_sum_odd_part_positive_for_every_modulus.S h k := by
  simp only [Arxiv.«2501.03234».S, Arxiv.«2501.03234».S',
    OMA.S_theta_sum_odd_part_positive_for_every_modulus.S,
    ← Nat.cast_mul, Nat.floor_div_eq_div]

theorem same : (type_of% @Arxiv.«2501.03234».conjecture_1_1) ↔ H1 := by
  constructor
  · intro h p hp ho
    exact (floorSum p) ▸ h p hp ho
  · intro h p hp ho
    rw [floorSum]
    exact h p hp ho

def LargePrimeResult : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 < p →
    0 < ∑ h ∈ Ico 1 p, ∑ j ∈ Ico 1 p,
      (-1 : ℤ) ^ (j + 1 + ⌊(h * j : ℚ) / p⌋₊)

theorem catalog (h : LargePrimeResult) :
    type_of% @Arxiv.«2501.03234».conjecture_1_1 := by
  intro p hp ho
  by_cases hn : 5 < p
  · exact h p hp hn
  · have := hp.two_le
    obtain rfl | rfl : p = 3 ∨ p = 5 := by
      obtain ⟨k, hk⟩ := ho
      omega
    · rw [floorSum]
      decide
    · rw [floorSum]
      decide

#print axioms floorSum
#print axioms same
#print axioms catalog

end ThetaPrimeCatalog
