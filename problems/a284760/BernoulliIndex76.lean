import BernoulliIndex68
-- Generate with generate_modular_sum.py 326415291109225291 50262760 688531 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum326415291109225291_50262760_688531
-- Generate with generate_modular_sum.py 197452549140391 4600246 58231 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum197452549140391_4600246_58231

namespace OMA.A284760

open Finset

theorem not_cube_688531_index70 : ¬ (688531 : ℤ) ^ 3 ∣ rangeMoment ℤ 688531 50262760 := by
  have hs : (∑ i ∈ range 688531, modularPower (688531 ^ 3) i 50262760) % 688531 ^ 3 =
      86347061050340618 := by
    simpa only [show (688531 : ℕ) ^ 3 = 326415291109225291 by decide] using
      ModularSum326415291109225291_50262760_688531.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 688531 50262760 86347061050340618
    hs (by decide) (by decide)

theorem not_cube_58231_index76 : ¬ (58231 : ℤ) ^ 3 ∣ rangeMoment ℤ 58231 4600246 := by
  have hs : (∑ i ∈ range 58231, modularPower (58231 ^ 3) i 4600246) % 58231 ^ 3 =
      157504952818450 := by
    simpa only [show (58231 : ℕ) ^ 3 = 197452549140391 by decide] using
      ModularSum197452549140391_4600246_58231.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 58231 4600246 157504952818450
    hs (by decide) (by decide)

/-- Below the stated input cutoff, an odd composite quartic zero
has no reduced Bernoulli index below 78. -/
theorem quartic_zero_short_index_ge_78_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    78 ≤ (n - 3) % (p - 1) :=
  quartic_zero_short_index_ge_78_of_cube_exclusions n p hn ho hcomp hp5 hpn hbound
    (quartic_zero_short_index_ge_70_below_2947939_mul_pred n p hn ho hcomp hp5 hpn hbound hz)
    not_cube_688531_index70 not_cube_58231_index76 hz

end OMA.A284760
