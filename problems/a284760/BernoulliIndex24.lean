import LowBernoulliIndices
-- Generate with generate_modular_sum.py 12084615040490599573 61959516 2294797 OUTPUT --block-size 4096 --blocks-per-module 1.
import ModularSum12084615040490599573_61959516_2294797

namespace OMA.A284760

open Finset

/-- The remaining candidate at index 24 fails the cube test. -/
theorem not_cube_2294797_index24 :
    ¬ (2294797 : ℤ) ^ 3 ∣ rangeMoment ℤ 2294797 61959516 := by
  have hs : (∑ i ∈ range 2294797, modularPower (2294797 ^ 3) i 61959516) % 2294797 ^ 3 =
      6982234076896944965 := by
    simpa only [show (2294797 : ℕ) ^ 3 = 12084615040490599573 by decide] using
      ModularSum12084615040490599573_61959516_2294797.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 2294797 61959516 6982234076896944965
    hs (by decide) (by decide)

/-- Index 24 cannot occur at a prime divisor of an odd quartic-zero input. -/
theorem quartic_zero_bernoulli_index_ge_twenty_six (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    26 ≤ (n - 3) % (p - 1) := by
  exact quartic_zero_bernoulli_index_ge_twenty_six_of_cube_exclusion n p hn ho hp hpn hd
    not_cube_2294797_index24

end OMA.A284760
