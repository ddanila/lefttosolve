import BernoulliIndex26
-- Generate each dependency with generate_modular_sum.py MODULUS EXPONENT PRIME OUTPUT.
import ModularSum817138135549_289816_9349
import ModularSum47793812466488327_11249990_362903

namespace OMA.A284760

open Finset

private theorem not_cube_9349_index28 :
    ¬ (9349 : ℤ) ^ 3 ∣ rangeMoment ℤ 9349 289816 := by
  have hs : (∑ i ∈ range 9349, modularPower (9349 ^ 3) i 289816) % 9349 ^ 3 =
      353635778846 := by
    simpa only [show (9349 : ℕ) ^ 3 = 817138135549 by decide] using
      ModularSum817138135549_289816_9349.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 9349 289816 353635778846
    hs (by decide) (by decide)

private theorem not_cube_362903_index28 :
    ¬ (362903 : ℤ) ^ 3 ∣ rangeMoment ℤ 362903 11249990 := by
  have hs : (∑ i ∈ range 362903, modularPower (362903 ^ 3) i 11249990) % 362903 ^ 3 =
      20402745161402280 := by
    simpa only [show (362903 : ℕ) ^ 3 = 47793812466488327 by decide] using
      ModularSum47793812466488327_11249990_362903.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 362903 11249990 20402745161402280
    hs (by decide) (by decide)

/-- Every reduced index in an odd quartic-zero input is at least 30. -/
theorem quartic_zero_bernoulli_index_ge_thirty (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    30 ≤ (n - 3) % (p - 1) :=
  quartic_zero_bernoulli_index_ge_thirty_of_cube_exclusions n p hn ho hp hpn hd
    not_cube_2294797_index24 not_cube_657931_index26 not_cube_9349_index28 not_cube_362903_index28

end OMA.A284760
