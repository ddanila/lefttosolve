import BernoulliIndexGcd
-- Generate with generate_modular_sum.py 175983167587319 2857986 56039 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum175983167587319_2857986_56039

namespace OMA.A284760

open Finset

theorem not_cube_56039_index48 : ¬ (56039 : ℤ) ^ 3 ∣ rangeMoment ℤ 56039 2857986 := by
  have hs : (∑ i ∈ range 56039, modularPower (56039 ^ 3) i 2857986) % 56039 ^ 3 =
      51979396311592 := by
    simpa only [show (56039 : ℕ) ^ 3 = 175983167587319 by decide] using
      ModularSum175983167587319_2857986_56039.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 56039 2857986 51979396311592
    hs (by decide) (by decide)

/-- Below the stated input cutoff, all reduced Bernoulli indices
of an odd composite quartic zero are at least 50. -/
theorem quartic_zero_short_index_ge_50_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    50 ≤ (n - 3) % (p - 1) := by
  exact quartic_zero_short_index_ge_50_of_cube_exclusion n p hn ho hcomp hp5 hpn hbound
    not_cube_56039_index48 hz

end OMA.A284760
