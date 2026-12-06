import BernoulliIndex76
-- Generate with generate_modular_sum.py 55694826945269 3246062 38189 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum55694826945269_3246062_38189

namespace OMA.A284760

open Finset

theorem not_cube_38189_index82 : ¬ (38189 : ℤ) ^ 3 ∣ rangeMoment ℤ 38189 3246062 := by
  have hs : (∑ i ∈ range 38189, modularPower (38189 ^ 3) i 3246062) % 38189 ^ 3 =
      12950589522480 := by
    simpa only [show (38189 : ℕ) ^ 3 = 55694826945269 by decide] using
      ModularSum55694826945269_3246062_38189.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 38189 3246062 12950589522480
    hs (by decide) (by decide)

/-- Below the stated input cutoff, an odd composite quartic zero
has no reduced Bernoulli index below 86. -/
theorem quartic_zero_short_index_ge_86_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    86 ≤ (n - 3) % (p - 1) :=
  quartic_zero_short_index_ge_86_of_cube_exclusion n p hn ho hcomp hp5 hpn hbound
    (quartic_zero_short_index_ge_78_below_2947939_mul_pred n p hn ho hcomp hp5 hpn hbound hz)
    not_cube_38189_index82 hz

end OMA.A284760
