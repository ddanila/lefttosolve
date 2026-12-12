import OMAReductions.R_OeisA230718_conjecture_R1_H1_R1
import OMAReductions.R_OeisA230718_conjecture_R1_H1_R3

/-! Prime-power endpoints for the odd-exponent suffix equation. -/

open Finset
open OMA.R_OeisA230718_conjecture_R1_H1_R3 (reflection_dvd)

namespace A230718

private theorem not_prefix (n N : ℕ) (hn : 3 < n) (ho : Odd n) (hN : 4 ≤ N) :
    (∑ i ∈ Ico 1 N, i ^ n) ≠ N ^ n := by
  intro he
  have hd := reflection_dvd (k := 0) (N := N) ho (by omega)
  rw [sum_eq_sum_Ico_succ_bot (by omega : 0 < N)] at hd
  simp only [zero_add, zero_pow (by omega : n ≠ 0), he] at hd
  have hc : Nat.Coprime (N - 1) N := by
    have hh : N = (N - 1) + 1 := by omega
    nth_rw 2 [hh]
    simp
  have ht := (hc.pow_right n).dvd_mul_right.mp hd
  have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) ht
  omega

private theorem prime_power_gap {p a n d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hlo : p ^ a < d) (hhi : d < 2 * p ^ a) :
    ¬ d ∣ 2 * (p ^ a) ^ n := by
  intro hd
  obtain ⟨b, c, hb, hc, hbc⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [← pow_mul] at hc
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hc
  rcases (Nat.dvd_prime Nat.prime_two).mp hb with rfl | rfl
  · have haj : a + 1 ≤ j := by
      by_contra! h
      have hh := Nat.pow_le_pow_right hp.pos (show j ≤ a by omega)
      simp only [one_mul] at hbc
      omega
    have hh := Nat.pow_le_pow_right hp.pos haj
    rw [pow_succ] at hh
    simp only [one_mul] at hbc
    rw [hbc] at hhi
    nlinarith only [hh, hhi, hp3, pow_pos hp.pos a]
  · have hja : j + 1 ≤ a := by
      by_contra! h
      have hh := Nat.pow_le_pow_right hp.pos (show a ≤ j by omega)
      omega
    have hh := Nat.pow_le_pow_right hp.pos hja
    rw [pow_succ] at hh
    rw [hbc] at hlo
    nlinarith only [hh, hlo, hp3, pow_pos hp.pos j]

/-- At odd exponents above three, an odd prime power cannot be the endpoint
of a consecutive-power suffix equal to the endpoint power. -/
theorem odd_prime_power_endpoint {p a n k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : 3 < n) (ho : Odd n) (hN : 3 ≤ p ^ a) (hk : k ∈ Icc 1 (p ^ a - 2)) :
    (∑ i ∈ Ico k (p ^ a), i ^ n) ≠ (p ^ a) ^ n := by
  intro he
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
  by_cases hk1 : k = 1
  · subst k
    by_cases hN4 : 4 ≤ p ^ a
    · exact not_prefix n (p ^ a) hn ho hN4 he
    · have hN3 : p ^ a = 3 := by omega
      rw [hN3] at he
      have hpair : 2 ^ n + 1 ^ n ≤ 3 ^ n := by
        simpa [show Ico 1 3 = ({2, 1} : Finset ℕ) by decide] using he.le
      have htest := OMA.R_OeisA230718_conjecture_R1_H1_R3.odd_exponent_obstruction
        (n := n) (N := 3) (k := 1) hn ho (by decide) (by decide)
        (by simpa using hpair) he
      omega
  · have hd := reflection_dvd (k := k) (N := p ^ a) ho (by omega)
    rw [he] at hd
    exact prime_power_gap hp hp3 (by omega) (by omega) hd

/-- A witness for an odd exponent has at least two distinct prime divisors
in its right endpoint. -/
theorem odd_endpoint_two_prime_factors {n N k : ℕ} (hn : 3 < n) (ho : Odd n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : 1 < N.primeFactors.card := by
  apply Finset.one_lt_card_iff_nontrivial.mpr
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ N)).mp
  intro hpp
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff N).mp hpp
  have hodd := OMA.R_OeisA230718_conjecture_R1_H1_R1.odd_endpoint_of_eq hn hN hk he
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_pow_self 2 ha.ne'))
  exact odd_prime_power_endpoint hp (by have := hp.two_le; omega) hn ho hN hk he

/-- Reflection at an odd exponent forces the start minus one and the
right endpoint to have a common prime divisor. -/
theorem odd_start_not_coprime {n N k : ℕ} (ho : Odd n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : ¬ Nat.Coprime N (k - 1) := by
  intro hc
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
  have hreflect := reflection_dvd (k := k) (N := N) ho (by omega)
  rw [he] at hreflect
  have hcop : Nat.Coprime (k + N - 1) N := by
    rw [show k + N - 1 = k - 1 + N by omega]
    exact (by simpa using hc.symm : Nat.Coprime (k - 1 + N) N)
  have hd := (hcop.pow_right n).dvd_mul_right.mp hreflect
  have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
  omega

/-- An odd-exponent witness must omit at least the first three positive
bases. -/
theorem odd_start_at_least_four {n N k : ℕ} (hn : 3 < n) (ho : Odd n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : 4 ≤ k := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
  have hodd := OMA.R_OeisA230718_conjecture_R1_H1_R1.odd_endpoint_of_eq hn hN hk he
  by_contra! hsmall
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · by_cases hN4 : 4 ≤ N
    · exact not_prefix n N hn ho hN4 he
    · have hN3 : N = 3 := by omega
      subst N
      exact odd_prime_power_endpoint (p := 3) (a := 1) (by decide) (by decide)
        hn ho (by decide) (by decide) he
  · exact odd_start_not_coprime ho hN hk he (by simp)
  · apply odd_start_not_coprime ho hN hk he
    change Nat.Coprime N 2
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h))).symm

/-- The starting base must exceed the least prime divisor of the endpoint. -/
theorem odd_start_gt_minFac {n N k : ℕ} (hn : 3 < n) (ho : Odd n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : N.minFac < k := by
  have hfour := odd_start_at_least_four hn ho hN hk he
  have hg : N.gcd (k - 1) ≠ 1 :=
    fun h => odd_start_not_coprime ho hN hk he (Nat.coprime_iff_gcd_eq_one.mpr h)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg
  have hNdiv := hd.trans (Nat.gcd_dvd_left N (k - 1))
  have hkdiv := hd.trans (Nat.gcd_dvd_right N (k - 1))
  have hlo := Nat.minFac_le_of_dvd hp.two_le hNdiv
  have hhi := Nat.le_of_dvd (by omega : 0 < k - 1) hkdiv
  omega

/-- At odd exponents, the omitted prefix is divisible by the right
endpoint itself. -/
theorem odd_endpoint_dvd_omitted_prefix {n N k : ℕ} (hn : 3 < n) (ho : Odd n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : N ∣ ∑ i ∈ Ico 1 k, i ^ n := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
  have hodd := OMA.R_OeisA230718_conjecture_R1_H1_R1.odd_endpoint_of_eq hn hN hk he
  have hc : Nat.Coprime N 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h))).symm
  have hfull : N ∣ ∑ i ∈ Ico 1 N, i ^ n := by
    have hd := reflection_dvd (k := 1) (N := N) ho (by omega)
    rw [show 1 + N - 1 = N by omega] at hd
    exact hc.dvd_mul_left.mp hd
  have hp := sum_Ico_consecutive (fun i : ℕ => i ^ n) hlo (show k ≤ N by omega)
  rw [← hp, he] at hfull
  exact (Nat.dvd_add_iff_left (dvd_pow_self _ (by omega : n ≠ 0))).mpr hfull

/-- Starting at four forces a single family of right endpoints. -/
theorem odd_start_four_shape {n N : ℕ} (hn : 3 < n) (ho : Odd n)
    (hN : 3 ≤ N) (hk : 4 ∈ Icc 1 (N - 2))
    (he : (∑ i ∈ Ico 4 N, i ^ n) = N ^ n) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ N = 3 * (2 * 3 ^ j - 1) := by
  have hn3 : 3 ∣ N := by
    by_contra h
    exact odd_start_not_coprime ho hN hk he
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h).symm)
  obtain ⟨a, rfl⟩ := hn3
  have hodd := OMA.R_OeisA230718_conjecture_R1_H1_R1.odd_endpoint_of_eq hn hN hk he
  have haOdd : Odd a := by
    obtain ⟨b, hb⟩ := hodd
    exact ⟨a / 2, by omega⟩
  have hdiv := reflection_dvd (k := 4) (N := 3 * a) ho
    (by have := (mem_Icc.mp hk).2; omega)
  rw [he, show 4 + 3 * a - 1 = 3 * (a + 1) by omega, mul_pow, ← mul_assoc] at hdiv
  have hc : Nat.Coprime (a + 1) a := by simp
  have hstep : a + 1 ∣ 2 * 3 ^ n :=
    (hc.pow_right n).dvd_mul_right.mp ((dvd_mul_left (a + 1) 3).trans hdiv)
  obtain ⟨b, c, hb, hc, hbc⟩ := exists_dvd_and_dvd_of_dvd_mul hstep
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hc
  rcases (Nat.dvd_prime Nat.prime_two).mp hb with rfl | rfl
  · have hb := (show Odd (3 : ℕ) by decide).pow (n := j)
    rw [← one_mul (3 ^ j), ← hbc] at hb
    obtain ⟨u, hu⟩ := hb
    obtain ⟨v, hv⟩ := haOdd
    omega
  · refine ⟨j, ?_, hj, ?_⟩
    · by_contra! h
      have hj0 : j = 0 := by omega
      subst j
      simp only [pow_zero, mul_one] at hbc
      have := (mem_Icc.mp hk).2
      omega
    · omega

/-- Starting at four excludes every right endpoint divisible by five. -/
theorem odd_start_four_five_not_dvd {n N : ℕ} (hn : 3 < n) (ho : Odd n)
    (hN : 3 ≤ N) (hk : 4 ∈ Icc 1 (N - 2))
    (he : (∑ i ∈ Ico 4 N, i ^ n) = N ^ n) : ¬ 5 ∣ N := by
  intro hd
  have hp := hd.trans (odd_endpoint_dvd_omitted_prefix hn ho hN hk he)
  have hc : Nat.Coprime 5 2 := by decide
  have hpair := reflection_dvd (k := 2) (N := 4) ho (by decide)
  have hdiv : 5 ∣ ∑ i ∈ Ico 2 4, i ^ n := hc.dvd_mul_left.mp hpair
  rw [sum_eq_sum_Ico_succ_bot (by decide : 1 < 4), one_pow] at hp
  exact (by decide : ¬ (5 : ℕ) ∣ 1) ((Nat.dvd_add_iff_left hdiv).mpr (by simpa using hp))

theorem odd_start_four_endpoint_ge_fifty_one {n N : ℕ} (hn : 3 < n) (ho : Odd n)
    (hN : 3 ≤ N) (hk : 4 ∈ Icc 1 (N - 2))
    (he : (∑ i ∈ Ico 4 N, i ^ n) = N ^ n) : 51 ≤ N := by
  obtain ⟨j, hj, _, rfl⟩ := odd_start_four_shape hn ho hN hk he
  have hj2 : 2 ≤ j := by
    by_contra! h
    have hj1 : j = 1 := by omega
    subst j
    exact odd_start_four_five_not_dvd hn ho hN hk he (by decide)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) hj2
  norm_num at hpow
  omega

end A230718
