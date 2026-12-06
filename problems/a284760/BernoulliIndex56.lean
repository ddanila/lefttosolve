import BernoulliIndex52
-- Generate with generate_modular_sum.py 1449073218392281 6676496 113161 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum1449073218392281_6676496_113161
-- Generate with generate_modular_sum.py 4409249768962739 9674758 163979 OUTPUT
-- using --block-size 1024 --blocks-per-module 4.
import ModularSum4409249768962739_9674758_163979

namespace OMA.A284760

open Finset

theorem not_cube_113161_index56 : ¬ (113161 : ℤ) ^ 3 ∣ rangeMoment ℤ 113161 6676496 := by
  have hs : (∑ i ∈ range 113161, modularPower (113161 ^ 3) i 6676496) % 113161 ^ 3 =
      421989544444634 := by
    simpa only [show (113161 : ℕ) ^ 3 = 1449073218392281 by decide] using
      ModularSum1449073218392281_6676496_113161.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 113161 6676496 421989544444634
    hs (by decide) (by decide)

theorem not_cube_163979_index56 : ¬ (163979 : ℤ) ^ 3 ∣ rangeMoment ℤ 163979 9674758 := by
  have hs : (∑ i ∈ range 163979, modularPower (163979 ^ 3) i 9674758) % 163979 ^ 3 =
      1068869108642191 := by
    simpa only [show (163979 : ℕ) ^ 3 = 4409249768962739 by decide] using
      ModularSum4409249768962739_9674758_163979.residue
  exact cube_not_dvd_rangeMoment_of_modular_sum 163979 9674758 1068869108642191
    hs (by decide) (by decide)

theorem quartic_zero_short_index_ge_58_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    58 ≤ (n - 3) % (p - 1) := by
  have hlo := quartic_zero_short_index_ge_56_below_2947939_mul_pred n p hn ho hcomp hp5 hpn hbound hz
  have hne := quartic_zero_short_index_ne_56_below_2947939_mul_pred n p hn ho hcomp hp5 hpn hbound
    not_cube_113161_index56 not_cube_163979_index56 hz
  obtain ⟨_, _, he, _⟩ := quartic_zero_bernoulli_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  rw [Nat.even_iff] at he
  omega

end OMA.A284760
