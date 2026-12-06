import BernoulliIndex58
-- Generate with generate_modular_sum.py 18967727806440769 17334782 266689 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum18967727806440769_17334782_266689
-- Generate with generate_modular_sum.py 1867364889605207 8743150 123143 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum1867364889605207_8743150_123143

namespace OMA.A284760

open Finset

theorem not_cube_266689_index62 : ¬ (266689 : ℤ) ^ 3 ∣ rangeMoment ℤ 266689 17334782 := by
  have hs : (∑ i ∈ range 266689, modularPower (266689 ^ 3) i 17334782) % 266689 ^ 3 =
      5871916755845760 := by
    simpa only [show (266689 : ℕ) ^ 3 = 18967727806440769 by decide] using
      ModularSum18967727806440769_17334782_266689.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 266689 17334782 5871916755845760
    hs (by decide) (by decide)

theorem not_cube_123143_index68 : ¬ (123143 : ℤ) ^ 3 ∣ rangeMoment ℤ 123143 8743150 := by
  have hs : (∑ i ∈ range 123143, modularPower (123143 ^ 3) i 8743150) % 123143 ^ 3 =
      1060811502499795 := by
    simpa only [show (123143 : ℕ) ^ 3 = 1867364889605207 by decide] using
      ModularSum1867364889605207_8743150_123143.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 123143 8743150 1060811502499795
    hs (by decide) (by decide)

/-- Below the stated input cutoff, an odd composite quartic zero
has no reduced Bernoulli index below 70. -/
theorem quartic_zero_short_index_ge_70_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    70 ≤ (n - 3) % (p - 1) :=
  quartic_zero_short_index_ge_70_of_cube_exclusions n p hn ho hcomp hp5 hpn hbound
    (quartic_zero_short_index_ge_62_below_2947939_mul_pred n p hn ho hcomp hp5 hpn hbound hz)
    not_cube_266689_index62 not_cube_123143_index68 hz

end OMA.A284760
