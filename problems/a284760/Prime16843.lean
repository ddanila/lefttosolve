import ModularSumBlocks
-- Generate this dependency with generate_modular_sum.py 4778134229107 16840 16843 OUTPUT.
import ModularSum4778134229107_16840_16843
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

/-- The prime input 16843 fails the quartic test. -/
theorem not_quartic_zero_16843 :
    ¬ 16843 ^ 4 ∣ ∑ i ∈ Ico 1 16843, i ^ (16843 - 2) := by
  intro hd
  have hp : Nat.Prime 16843 := by norm_num
  have hc := ((prime_obstructions_of_quartic_zero 16843 (by decide) (by decide) hd).2
    16843 hp (dvd_refl _)).2
  have hs : (∑ i ∈ range 16843, modularPower (16843 ^ 3) i 16840) % 16843 ^ 3 = 2208784249114 := by
    simpa only [show (16843 : ℕ) ^ 3 = 4778134229107 by decide] using
      ModularSum4778134229107_16840_16843.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 16843 16840 2208784249114
    hs (by decide) (by decide) hc

end OMA.A284760
