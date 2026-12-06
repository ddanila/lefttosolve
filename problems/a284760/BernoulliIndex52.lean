import BernoulliIndex48
-- Generate with generate_modular_sum.py 202686118963021 3230752 58741 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum202686118963021_3230752_58741

namespace OMA.A284760

open Finset

theorem not_cube_58741_index52 : ¬ (58741 : ℤ) ^ 3 ∣ rangeMoment ℤ 58741 3230752 := by
  have hs : (∑ i ∈ range 58741, modularPower (58741 ^ 3) i 3230752) % 58741 ^ 3 =
      172708130819293 := by
    simpa only [show (58741 : ℕ) ^ 3 = 202686118963021 by decide] using
      ModularSum202686118963021_3230752_58741.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 58741 3230752 172708130819293
    hs (by decide) (by decide)

/-- Below the stated input cutoff, all reduced Bernoulli indices
of an odd composite quartic zero are at least 54. -/
theorem quartic_zero_short_index_ge_54_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    54 ≤ (n - 3) % (p - 1) :=
  quartic_zero_short_index_ge_54_of_cube_exclusions n p hn ho hcomp hp5 hpn hbound
    not_cube_56039_index48 not_cube_58741_index52 hz

theorem quartic_zero_short_index_ge_56_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    56 ≤ (n - 3) % (p - 1) := by
  have hlo := quartic_zero_short_index_ge_54_below_2947939_mul_pred n p hn ho hcomp hp5 hpn hbound hz
  have hne := quartic_zero_short_index_ne_54_below_2947939_mul_pred n p hn ho hcomp hp5 hpn hbound hz
  obtain ⟨_, _, he, _⟩ := quartic_zero_bernoulli_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  rw [Nat.even_iff] at he
  omega

end OMA.A284760
