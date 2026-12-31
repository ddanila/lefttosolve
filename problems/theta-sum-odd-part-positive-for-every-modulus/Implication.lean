import OMAReductions.R_theta_sum_odd_part_positive_for_every_modulus_R1

/-! Compare the two quantitative lower bounds in Renneson's theorem
    with the odd-prime part of the merged reduction. -/

namespace ThetaPrimeComparison

open Finset OMA.S_theta_sum_odd_part_positive_for_every_modulus
open OMA.R_theta_sum_odd_part_positive_for_every_modulus_R1

def total (p : ℕ) : ℤ :=
  ∑ h ∈ Ico 1 p, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (j + 1 + h * j / p)

def Renneson : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    max ((p : ℝ) / 1250) (p * Real.log p / 46250) < (total p : ℝ)

theorem prime (h : Renneson) : H1 := by
  intro p hp _
  change 0 < total p
  have ppos := hp.pos
  have low : 0 < (p : ℝ) / 1250 := by positivity
  have t := lt_trans (lt_of_lt_of_le low (le_max_left _ _)) (h p hp)
  exact_mod_cast t

theorem sufficient (h : Renneson) (comp : H2) :
    type_of% @OMA.S_theta_sum_odd_part_positive_for_every_modulus.main :=
  OMA.R_theta_sum_odd_part_positive_for_every_modulus_R1.main (prime h) comp

#print axioms prime
#print axioms sufficient

end ThetaPrimeComparison
