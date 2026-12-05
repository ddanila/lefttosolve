import BernoulliIndex24
-- Generate with generate_modular_sum.py 284800697849885491 19079996 657931 OUTPUT --block-size 4096 --blocks-per-module 1.
import ModularSum284800697849885491_19079996_657931

namespace OMA.A284760

open Finset

/-- The remaining candidate at index 26 fails the cube test. -/
theorem not_cube_657931_index26 :
    ¬ (657931 : ℤ) ^ 3 ∣ rangeMoment ℤ 657931 19079996 := by
  have hs : (∑ i ∈ range 657931, modularPower (657931 ^ 3) i 19079996) % 657931 ^ 3 =
      229851773745284151 := by
    simpa only [show (657931 : ℕ) ^ 3 = 284800697849885491 by decide] using
      ModularSum284800697849885491_19079996_657931.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 657931 19079996 229851773745284151
    hs (by decide) (by decide)

/-- Every reduced index in an odd quartic-zero input is at least 28. -/
theorem quartic_zero_bernoulli_index_ge_twenty_eight (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    28 ≤ (n - 3) % (p - 1) :=
  quartic_zero_bernoulli_index_ge_twenty_eight_of_cube_exclusions n p hn ho hp hpn hd
    not_cube_2294797_index24 not_cube_657931_index26

end OMA.A284760
