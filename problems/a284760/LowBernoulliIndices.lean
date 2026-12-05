import PrimeBatch3499
-- Generate each modular sum with generate_modular_sum.py MODULUS EXPONENT PRIME OUTPUT.
import ModularSum47320086113_68720_3617
import ModularSum84413868595363_921204_43867
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

private def smallBernoulli' (n : ℕ) : ℚ :=
  ([1, 1/2, 1/6, 0, -1/30, 0, 1/42, 0, -1/30, 0, 5/66, 0, -691/2730, 0, 7/6,
    0, -3617/510, 0, 43867/798, 0, -174611/330, 0, 854513/138, 0, -236364091/2730] : List ℚ)[n]?.getD 0

private theorem smallBernoulli'_recurrence :
    ∀ n : Fin 25, smallBernoulli' n =
      1 - ∑ j ∈ range n.val, (n.val.choose j : ℚ) / (n.val - j + 1) * smallBernoulli' j := by
  decide +kernel

private theorem bernoulli'_eq_small (n : ℕ) (hn : n < 25) : bernoulli' n = smallBernoulli' n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [bernoulli'_def n, smallBernoulli'_recurrence ⟨n, hn⟩]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [ih j hj' (hj'.trans hn)]

private theorem bernoulli_eq_small (n : ℕ) (hn : n < 25) (h1 : n ≠ 1) :
    bernoulli n = smallBernoulli' n :=
  (bernoulli_eq_bernoulli'_of_ne_one h1).trans (bernoulli'_eq_small n hn)

set_option maxHeartbeats 1000000 in
/-- The even indices below 24 cannot occur at a prime divisor of
an odd quartic-zero input. All possible prime divisors of their numerators are either in the verified
prime screen or fail a separate cube test. -/
theorem quartic_zero_bernoulli_index_ge_twenty_four (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    24 ≤ (n - 3) % (p - 1) := by
  obtain ⟨hl, hu, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp hpn hd
  generalize hk : (n - 3) % (p - 1) = k at hl hu he hb hcombo ⊢
  by_contra! h
  have hc : k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨
      k = 16 ∨ k = 18 ∨ k = 20 ∨ k = 22 := by
    rw [Nat.even_iff] at he
    omega
  have hnabs : p ∣ (bernoulli k).num.natAbs := Int.natCast_dvd.mp hb
  have hsmall (b : ℕ) (hb : 0 < b) (hlt : b < p) (heq : (bernoulli k).num.natAbs = b) : False :=
    (not_le_of_gt hlt) (Nat.le_of_dvd hb (heq ▸ hnabs))
  have hno (hp' : p ≤ 3499) : False :=
    not_quartic_zero_of_prime_dvd_up_to_3499 n p hn ho hp hp' hpn hd
  have hcube := (admissible_prime_cube_class_iff_bernoulli p k hp hl (by omega) he
    ((prime_square_dvd_moment_iff_bernoulli_num p k (by omega) (by omega)).mpr hb)).mpr hcombo
  change (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (p * (k + 3) - 3) at hcube
  rcases hc with h4 | h6 | h8 | h10 | h12 | h14 | h16 | h18 | h20 | h22
  · exact hsmall 1 (by decide) (by omega) (h4.symm ▸ (by
      rw [bernoulli_eq_small 4 (by decide) (by decide)]
      decide +kernel : (bernoulli 4).num.natAbs = 1))
  · exact hsmall 1 (by decide) (by omega) (h6.symm ▸ (by
      rw [bernoulli_eq_small 6 (by decide) (by decide)]
      decide +kernel : (bernoulli 6).num.natAbs = 1))
  · exact hsmall 1 (by decide) (by omega) (h8.symm ▸ (by
      rw [bernoulli_eq_small 8 (by decide) (by decide)]
      decide +kernel : (bernoulli 8).num.natAbs = 1))
  · exact hsmall 5 (by decide) (by omega) (h10.symm ▸ (by
      rw [bernoulli_eq_small 10 (by decide) (by decide)]
      decide +kernel : (bernoulli 10).num.natAbs = 5))
  · have hdvd : p ∣ 691 := by
      rwa [h12, show (bernoulli 12).num.natAbs = 691 by
        rw [bernoulli_eq_small 12 (by decide) (by decide)]
        decide +kernel] at hnabs
    have hc := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num : Nat.Prime 691)).mp hdvd
    exact hno (by omega)
  · exact hsmall 7 (by decide) (by omega) (h14.symm ▸ (by
      rw [bernoulli_eq_small 14 (by decide) (by decide)]
      decide +kernel : (bernoulli 14).num.natAbs = 7))
  · have hdvd : p ∣ 3617 := by
      rwa [h16, show (bernoulli 16).num.natAbs = 3617 by
        rw [bernoulli_eq_small 16 (by decide) (by decide)]
        decide +kernel] at hnabs
    have hc := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num : Nat.Prime 3617)).mp hdvd
    rw [h16, hc] at hcube
    have hm : (∑ i ∈ range 3617, modularPower (3617 ^ 3) i 68720) % 3617 ^ 3 = 10623143468 := by
      simpa only [show (3617 : ℕ) ^ 3 = 47320086113 by decide] using ModularSum47320086113_68720_3617.residue
    have hc' : (3617 : ℤ) ^ 3 ∣ rangeMoment ℤ 3617 68720 := hcube
    exact cube_not_dvd_rangeMoment_of_modular_sum 3617 68720 10623143468 hm (by decide) (by decide) hc'
  · have hdvd : p ∣ 43867 := by
      rwa [h18, show (bernoulli 18).num.natAbs = 43867 by
        rw [bernoulli_eq_small 18 (by decide) (by decide)]
        decide +kernel] at hnabs
    have hc := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by norm_num : Nat.Prime 43867)).mp hdvd
    rw [h18, hc] at hcube
    have hm : (∑ i ∈ range 43867, modularPower (43867 ^ 3) i 921204) % 43867 ^ 3 = 51969939798823 := by
      simpa only [show (43867 : ℕ) ^ 3 = 84413868595363 by decide] using ModularSum84413868595363_921204_43867.residue
    have hc' : (43867 : ℤ) ^ 3 ∣ rangeMoment ℤ 43867 921204 := hcube
    exact cube_not_dvd_rangeMoment_of_modular_sum 43867 921204 51969939798823 hm (by decide) (by decide) hc'
  · have hdvd : p ∣ 283 * 617 := by
      rwa [h20, show (bernoulli 20).num.natAbs = 283 * 617 by
        rw [bernoulli_eq_small 20 (by decide) (by decide)]
        decide +kernel] at hnabs
    rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h | h <;>
      exact hno ((Nat.le_of_dvd (by decide) h).trans (by decide))
  · have hdvd : p ∣ 11 * 131 * 593 := by
      rwa [h22, show (bernoulli 22).num.natAbs = 11 * 131 * 593 by
        rw [bernoulli_eq_small 22 (by decide) (by decide)]
        decide +kernel] at hnabs
    have hp' : p.Prime := Fact.out
    rcases hp'.dvd_mul.mp hdvd with h | h
    · rcases hp'.dvd_mul.mp h with h | h <;>
        exact hno ((Nat.le_of_dvd (by decide) h).trans (by decide))
    · exact hno ((Nat.le_of_dvd (by decide) h).trans (by decide))

/-- The only remaining cube certificate needed to exclude index 24
is the one at the prime 2294797. -/
theorem quartic_zero_bernoulli_index_ge_twenty_six_of_cube_exclusion
    (n p : ℕ) [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2))
    (hcert : ¬ (2294797 : ℤ) ^ 3 ∣ rangeMoment ℤ 2294797 61959516) :
    26 ≤ (n - 3) % (p - 1) := by
  obtain ⟨hl, hu, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp hpn hd
  have h24 := quartic_zero_bernoulli_index_ge_twenty_four n p hn ho hp hpn hd
  generalize (n - 3) % (p - 1) = k at hl hu he hb hcombo h24 ⊢
  by_contra! h
  have hk : k = 24 := by
    rw [Nat.even_iff] at he
    omega
  have hnum : p ∣ (bernoulli k).num.natAbs := Int.natCast_dvd.mp hb
  have hfac : p ∣ 103 * 2294797 := by
    rwa [hk, show (bernoulli 24).num.natAbs = 103 * 2294797 by
      rw [bernoulli_eq_small 24 (by decide) (by decide)]
      decide +kernel] at hnum
  have hp' : p.Prime := Fact.out
  rcases hp'.dvd_mul.mp hfac with ha | ha
  · have hsmall := Nat.le_of_dvd (by decide : 0 < 103) ha
    exact not_quartic_zero_of_prime_dvd_up_to_3499 n p hn ho hp (by omega) hpn hd
  · have hc := (Nat.prime_dvd_prime_iff_eq hp' (by norm_num : Nat.Prime 2294797)).mp ha
    have hs := (prime_square_dvd_moment_iff_bernoulli_num p k (by omega) (by omega)).mpr hb
    have hcub := (admissible_prime_cube_class_iff_bernoulli p k hp hl (by omega) he hs).mpr hcombo
    change (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (p * (k + 3) - 3) at hcub
    rw [hk, hc] at hcub
    exact hcert hcub

end OMA.A284760
