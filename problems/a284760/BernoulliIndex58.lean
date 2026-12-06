import BernoulliIndex56
-- Generate with generate_modular_sum.py 6508513385135243 11389124 186707 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum6508513385135243_11389124_186707

namespace OMA.A284760

open Finset

theorem not_cube_186707_index58 : ¬ (186707 : ℤ) ^ 3 ∣ rangeMoment ℤ 186707 11389124 := by
  have hs : (∑ i ∈ range 186707, modularPower (186707 ^ 3) i 11389124) % 186707 ^ 3 =
      5986736331523411 := by
    simpa only [show (186707 : ℕ) ^ 3 = 6508513385135243 by decide] using
      ModularSum6508513385135243_11389124_186707.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 186707 11389124 5986736331523411
    hs (by decide) (by decide)

/-- Below the stated input cutoff, an odd composite quartic zero
has no reduced Bernoulli index below 62. -/
theorem quartic_zero_short_index_ge_62_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    62 ≤ (n - 3) % (p - 1) :=
  quartic_zero_short_index_ge_62_of_cube_exclusion n p hn ho hcomp hp5 hpn hbound
    (quartic_zero_short_index_ge_58_below_2947939_mul_pred n p hn ho hcomp hp5 hpn hbound hz)
    not_cube_186707_index58 hz

end OMA.A284760
