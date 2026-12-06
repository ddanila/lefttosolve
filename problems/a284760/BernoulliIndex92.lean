import BernoulliIndex82
-- Generate with generate_modular_sum.py 10025996500547 1919104 21563 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum10025996500547_1919104_21563
-- Generate with generate_modular_sum.py 1260516987408167 10262182 108023 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum1260516987408167_10262182_108023

namespace OMA.A284760

open Finset

theorem not_cube_21563_index86 : ¬ (21563 : ℤ) ^ 3 ∣ rangeMoment ℤ 21563 1919104 := by
  have hs : (∑ i ∈ range 21563, modularPower (21563 ^ 3) i 1919104) % 21563 ^ 3 =
      2398743957071 := by
    simpa only [show (21563 : ℕ) ^ 3 = 10025996500547 by decide] using
      ModularSum10025996500547_1919104_21563.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 21563 1919104 2398743957071
    hs (by decide) (by decide)

theorem not_cube_108023_index92 : ¬ (108023 : ℤ) ^ 3 ∣ rangeMoment ℤ 108023 10262182 := by
  have hs : (∑ i ∈ range 108023, modularPower (108023 ^ 3) i 10262182) % 108023 ^ 3 =
      158044509756776 := by
    simpa only [show (108023 : ℕ) ^ 3 = 1260516987408167 by decide] using
      ModularSum1260516987408167_10262182_108023.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 108023 10262182 158044509756776
    hs (by decide) (by decide)

/-- Below the stated input cutoff, an odd composite quartic zero
has no reduced Bernoulli index below 96. -/
theorem quartic_zero_short_index_ge_96_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    96 ≤ (n - 3) % (p - 1) :=
  quartic_zero_short_index_ge_96_of_cube_exclusions n p hn ho hcomp hp5 hpn hbound
    (quartic_zero_short_index_ge_86_below_2947939_mul_pred n p hn ho hcomp hp5 hpn hbound hz)
    not_cube_21563_index86 not_cube_108023_index92 hz

end OMA.A284760
