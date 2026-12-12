import EndpointBounds
import EvenPrimeLengths
import OMAReductions.R_OeisA230718_conjecture_R1_H1_R4
import OMAReductions.R_OeisA230718_conjecture_R1_H1_R1_H2_R1

/-! The endpoint window for the exact A230718 suffix equation. -/

open Finset

namespace A230718

private theorem witness_last_pair {n N k : ℕ} (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (N - 1) ^ n + (N - 2) ^ n ≤ N ^ n := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hsub : ({N - 1, N - 2} : Finset ℕ) ⊆ Ico k N := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hpair := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i ^ n) hsub
    (fun i _ _ => Nat.zero_le _)
  rw [sum_insert (by simp only [mem_singleton]; omega), sum_singleton, hs] at hpair
  exact hpair

private theorem even_witness_length {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) (he : Even n)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    2 * 2 ^ (padicValNat 2 n + 2) + 2 ≤ N - k := by
  have ho := OMA.R_OeisA230718_conjecture_R1_H1_R1.odd_endpoint_of_eq hn hN hk hs
  have hlen := OMA.R_OeisA230718_conjecture_R1_H1_R4.even_length_bound
    (by omega : 4 ≤ n) he hN hk (witness_last_pair hN hk hs) hs
  rw [Nat.odd_iff.mp ho] at hlen
  have hpow : 0 < (2 : ℕ) ^ (padicValNat 2 n + 2) := by positivity
  omega

/-- The window applies to every witness above exponent three. -/
theorem witness_endpoint_window {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (n : ℝ) < ((N : ℝ) - 1 / 2) * Real.log 2 ∧ 6931 * N < 10000 * n + 97034 := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have he := OMA.R_OeisA230718_conjecture_R1_H1_R1_H2_R1.exponent_even hn hN hk hs
  have hlen := even_witness_length hn hN hk he hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := one_le_padicValNat_of_dvd (by omega : n ≠ 0) he.two_dvd
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 ≤ padicValNat 2 n + 2 by omega)
  norm_num at hp
  exact ⟨endpoint_log_lower_centered (by omega) (by omega) hs,
    endpoint_upper_of_fourteen_terms (by omega) (by omega) hs⟩

private theorem no_exponent_ten_in_window :
    ∀ (m : Fin 10) (k : Fin 11),
      (∑ i ∈ Ico k.val (m.val + 19), i ^ 10) ≠ (m.val + 19) ^ 10 := by
  decide +kernel

private theorem no_exponent_twenty_in_window :
    ∀ (m : Fin 8) (k : Fin 9),
      (∑ i ∈ Ico k.val (m.val + 35), i ^ 20) ≠ (m.val + 35) ^ 20 := by
  decide +kernel

private theorem no_exponent_forty_in_window :
    ∀ (m : Fin 5) (k : Fin 6),
      (∑ i ∈ Ico k.val (m.val + 67), i ^ 40) ≠ (m.val + 67) ^ 40 := by
  decide +kernel

/-- No positive power of two times five can be the exponent of a witness. -/
theorem no_exponent_five_times_two_pow {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) :
    (∑ i ∈ Ico k N, i ^ (5 * 2 ^ v)) ≠ N ^ (5 * 2 ^ v) := by
  intro hs
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : 3 < 5 * 2 ^ v := by
    have := pow_pos (by decide : 0 < (2 : ℕ)) v
    omega
  have he := OMA.R_OeisA230718_conjecture_R1_H1_R1_H2_R1.exponent_even hn hN hk hs
  have hlen := even_witness_length hn hN hk he hs
  have hval : padicValNat 2 (5 * 2 ^ v) = v := by
    rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
    simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
  rw [hval, pow_add] at hlen
  norm_num only [show (2 : ℕ) ^ 2 = 4 by decide] at hlen
  have hu := (witness_endpoint_window hn hN hk hs).2
  have hv4 : v < 4 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hpow
    omega
  interval_cases v
  · norm_num at hs hu hlen
    exact no_exponent_ten_in_window ⟨N - 19, by omega⟩ ⟨k, by omega⟩
      (by change (∑ i ∈ Ico k (N - 19 + 19), i ^ 10) = (N - 19 + 19) ^ 10
          rwa [Nat.sub_add_cancel (by omega : 19 ≤ N)])
  · norm_num at hs hu hlen
    exact no_exponent_twenty_in_window ⟨N - 35, by omega⟩ ⟨k, by omega⟩
      (by change (∑ i ∈ Ico k (N - 35 + 35), i ^ 20) = (N - 35 + 35) ^ 20
          rwa [Nat.sub_add_cancel (by omega : 35 ≤ N)])
  · norm_num at hs hu hlen
    exact no_exponent_forty_in_window ⟨N - 67, by omega⟩ ⟨k, by omega⟩
      (by change (∑ i ∈ Ico k (N - 67 + 67), i ^ 40) = (N - 67 + 67) ^ 40
          rwa [Nat.sub_add_cancel (by omega : 67 ≤ N)])

/-- The suffix length is determined by an integral number of dyadic
blocks, with a correction depending on the starting base's parity. -/
theorem witness_length_blocks {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ∃ j : ℕ, 0 < j ∧
      N - k = 2 * 2 ^ (padicValNat 2 n + 2) * j + 3 - k % 2 := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have he := OMA.R_OeisA230718_conjecture_R1_H1_R1_H2_R1.exponent_even hn hN hk hs
  have ho := OMA.R_OeisA230718_conjecture_R1_H1_R1.odd_endpoint_of_eq hn hN hk hs
  have hc := OMA.R_OeisA230718_conjecture_R1_H1_R4.length_congruence
    (by omega : 4 ≤ n) he (by omega : k ≤ N) hs
  have hlen := even_witness_length hn hN hk he hs
  have ho' := Nat.odd_iff.mp ho
  have hpow : 0 < (2 : ℕ) ^ (padicValNat 2 n + 2) := by positivity
  rw [ho'] at hc
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ N / 2 - k / 2)).mp hc.symm
  have hcount : N / 2 - k / 2 = 2 ^ (padicValNat 2 n + 2) * j + 1 := by omega
  have hj0 : 0 < j := by
    by_contra! h
    have hz : j = 0 := by omega
    rw [hz, mul_zero] at hcount
    omega
  refine ⟨j, hj0, ?_⟩
  rw [mul_assoc]
  omega

private theorem one_dyadic_block_length {n v N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hval : padicValNat 2 n = v) (hcap : 10000 * n + 97034 ≤ 6931 * (16 * 2 ^ v + 3)) :
    N - k = 8 * 2 ^ v + 3 - k % 2 := by
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  rw [hval, pow_add] at hlen
  have hscale : 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v := by ring
  rw [hscale] at hlen
  have hu := (witness_endpoint_window hn hN hk hs).2
  have hj1 : j = 1 := by
    by_contra h
    have hmul : 16 * 2 ^ v ≤ (8 * 2 ^ v) * j := by
      calc
        _ = (8 * 2 ^ v) * 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hk1 := (mem_Icc.mp hk).1
    omega
  simpa [hj1] using hlen

/-- Exponents with odd part seven allow exactly one dyadic block of
odd bases, in addition to the required residue one. -/
theorem seven_times_two_pow_length {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    N - k = 8 * 2 ^ v + 3 - k % 2 := by
  have hpow : 2 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v by omega)
  have hn : 3 < 7 * 2 ^ v := by omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 (7 * 2 ^ v) = v := by
    rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
    simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 7)]
  exact one_dyadic_block_length hn hN hk hs hval (by omega)

private theorem block_length_mod {j v N k period modulus : ℕ}
    (hlen : N - k = 8 * j * 2 ^ v + 3 - k % 2)
    (hperiod : 2 ^ period ≡ 1 [MOD modulus]) :
    (N - k) % modulus = (8 * j * 2 ^ (v % period) + (3 - k % 2)) % modulus := by
  have hpow : 2 ^ v ≡ 2 ^ (v % period) [MOD modulus] := by
    conv_lhs => rw [← Nat.mod_add_div v period]
    rw [pow_add, pow_mul]
    simpa using (hperiod.pow (v / period)).mul_left (2 ^ (v % period))
  have hsum : N - k = 8 * j * 2 ^ v + (3 - k % 2) := by omega
  rw [hsum]
  exact (hpow.mul_left (8 * j)).add_right (3 - k % 2)

private theorem one_block_length_mod {v N k period modulus : ℕ}
    (hlen : N - k = 8 * 2 ^ v + 3 - k % 2)
    (hperiod : 2 ^ period ≡ 1 [MOD modulus]) :
    (N - k) % modulus = (8 * 2 ^ (v % period) + (3 - k % 2)) % modulus := by
  simpa only [mul_one] using block_length_mod (j := 1) (by simpa only [mul_one] using hlen) hperiod

private theorem seven_times_two_pow_length_mod {v N k period modulus : ℕ}
    (hv : 0 < v) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v))
    (hperiod : 2 ^ period ≡ 1 [MOD modulus]) :
    (N - k) % modulus = (8 * 2 ^ (v % period) + (3 - k % 2)) % modulus := by
  exact one_block_length_mod (seven_times_two_pow_length hv hN hk hs) hperiod

/-- For odd part seven, a right endpoint divisible by three restricts both
the valuation of the exponent and the parity of the starting base. -/
theorem seven_times_two_pow_endpoint_three {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) (hthree : 3 ∣ N)
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    ((v % 6 = 1 ∨ v % 6 = 4) ∧ k % 2 = 1) ∨
    ((v % 6 = 2 ∨ v % 6 = 3) ∧ k % 2 = 0) := by
  have heven : Even (7 * 2 ^ v) :=
    (even_iff_two_dvd.mpr (dvd_pow_self 2 hv.ne')).mul_left 7
  have hres := suffix_length_mod_nine (by positivity) heven hthree
    (by have := (mem_Icc.mp hk).2; omega) hs
  rw [seven_times_two_pow_length_mod hv hN hk hs (by decide : 2 ^ 6 ≡ 1 [MOD 9])] at hres
  have hvmod := Nat.mod_lt v (by decide : 0 < 6)
  have hkmod := Nat.mod_lt k (by decide : 0 < 2)
  generalize v % 6 = a at hvmod hres ⊢
  generalize k % 2 = b at hkmod hres ⊢
  interval_cases a <;> interval_cases b <;> norm_num at hres <;> norm_num

/-- Two valuation classes prescribe the starting parity at every endpoint. -/
theorem seven_times_two_pow_start_parity {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    (v % 6 = 3 → k % 2 = 0) ∧ (v % 6 = 4 → k % 2 = 1) := by
  have heven : Even (7 * 2 ^ v) :=
    (even_iff_two_dvd.mpr (dvd_pow_self 2 hv.ne')).mul_left 7
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hres := suffix_length_not_three_or_five (by positivity) heven (by omega) (by omega) hs
  rw [seven_times_two_pow_length_mod hv hN hk hs (by decide : 2 ^ 6 ≡ 1 [MOD 9])] at hres
  have hkmod := Nat.mod_lt k (by decide : 0 < 2)
  generalize k % 2 = b at hkmod hres ⊢
  constructor <;> intro hvmod <;> rw [hvmod] at hres <;>
    interval_cases b <;> norm_num at hres <;> norm_num

/-- The congruence modulo 25 eliminates six infinite families with odd
part seven and valuation at least two. -/
theorem seven_times_two_pow_valuation_exclusions {v N k : ℕ} (hv : 2 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    v % 20 ∉ ({0, 2, 3, 16, 17, 18} : Finset ℕ) := by
  have hd : 4 ∣ 7 * 2 ^ v := by
    have hpow : 2 ^ 2 ∣ 2 ^ v := pow_dvd_pow 2 hv
    exact dvd_mul_of_dvd_right hpow 7
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hres := suffix_length_exclusions_mod_twenty_five (by positivity) hd
    (by omega) (by omega) hs
  rw [seven_times_two_pow_length_mod (by omega) hN hk hs
    (by decide : 2 ^ 20 ≡ 1 [MOD 25])] at hres
  have htable : ∀ a : Fin 20, ∀ b : Fin 2,
      (8 * 2 ^ a.val + (3 - b.val)) % 25 ∉
        ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ) →
        a.val ∉ ({0, 2, 3, 16, 17, 18} : Finset ℕ) := by decide
  exact htable ⟨v % 20, Nat.mod_lt _ (by decide)⟩
    ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hres

/-- Together the congruences modulo nine and 25 eliminate five additional
valuation classes for odd part seven. -/
theorem seven_times_two_pow_combined_exclusions {v N k : ℕ} (hv : 2 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    v % 60 ∉ ({4, 10, 15, 21, 45} : Finset ℕ) := by
  have hd : 4 ∣ 7 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv) 7
  have heven : Even (7 * 2 ^ v) := even_iff_two_dvd.mpr (dvd_trans (by decide) hd)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hnine := suffix_length_not_three_or_five (by positivity) heven (by omega) (by omega) hs
  have htwentyfive := suffix_length_exclusions_mod_twenty_five (by positivity) hd
    (by omega) (by omega) hs
  rw [seven_times_two_pow_length_mod (by omega) hN hk hs
    (by decide : 2 ^ 60 ≡ 1 [MOD 9])] at hnine
  rw [seven_times_two_pow_length_mod (by omega) hN hk hs
    (by decide : 2 ^ 60 ≡ 1 [MOD 25])] at htwentyfive
  have htable : ∀ a : Fin 60, ∀ b : Fin 2,
      (8 * 2 ^ a.val + (3 - b.val)) % 9 ≠ 3 →
      (8 * 2 ^ a.val + (3 - b.val)) % 9 ≠ 5 →
      (8 * 2 ^ a.val + (3 - b.val)) % 25 ∉
        ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ) →
        a.val ∉ ({4, 10, 15, 21, 45} : Finset ℕ) := by decide
  exact htable ⟨v % 60, Nat.mod_lt _ (by decide)⟩
    ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hnine.1 hnine.2 htwentyfive

private theorem block_prime_test {j n v N k p period : ℕ}
    (hn : 0 < n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * j * 2 ^ v + 3 - k % 2)
    (hp : p.Prime) (hd : p - 1 ∣ n) (hperiod : 2 ^ period ≡ 1 [MOD p * p]) :
    let r := (8 * j * 2 ^ (v % period) + (3 - k % 2)) % (p * p)
    (r - r / p) % p ≤ 2 := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hcount := prime_suffix_count_mod_le_two hp hn
    hd (by omega) (by omega) hs
  rw [prefix_count_mod_square hp.pos, block_length_mod hlen hperiod] at hcount
  exact hcount

private theorem one_block_prime_test {n v N k p period : ℕ}
    (hn : 0 < n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v + 3 - k % 2)
    (hp : p.Prime) (hd : p - 1 ∣ n) (hperiod : 2 ^ period ≡ 1 [MOD p * p]) :
    let r := (8 * 2 ^ (v % period) + (3 - k % 2)) % (p * p)
    (r - r / p) % p ≤ 2 := by
  simpa only [mul_one] using block_prime_test (j := 1) hn hN hk hs
    (by simpa only [mul_one] using hlen) hp hd hperiod

/-- The suffix length test for a qualifying prime reduces to a
valuation residue and the starting parity. -/
theorem seven_times_two_pow_prime_test {v N k p period : ℕ}
    (hv : 0 < v) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v))
    (hp : p.Prime) (hd : p - 1 ∣ 7 * 2 ^ v)
    (hperiod : 2 ^ period ≡ 1 [MOD p * p]) :
    let r := (8 * 2 ^ (v % period) + (3 - k % 2)) % (p * p)
    (r - r / p) % p ≤ 2 := by
  exact one_block_prime_test (by positivity) hN hk hs
    (seven_times_two_pow_length hv hN hk hs) hp hd hperiod

/-- For valuation at least four, the length test for the prime 17
depends only on the valuation modulo 136 and the starting parity. -/
theorem seven_times_two_pow_mod_seventeen {v N k : ℕ} (hv : 4 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    let r := (8 * 2 ^ (v % 136) + (3 - k % 2)) % 289
    (r - r / 17) % 17 ≤ 2 :=
  seven_times_two_pow_prime_test (by omega) hN hk hs (by decide : Nat.Prime 17)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv) 7) (by decide : 2 ^ 136 ≡ 1 [MOD 17 * 17])

/-- Exactly 32 valuation residues admit at least one starting parity
in the necessary test for the prime 17. -/
theorem seven_times_two_pow_mod_seventeen_residue_count :
    ((range 136).filter fun a =>
      ∃ b : Fin 2, let r := (8 * 2 ^ a + (3 - b.val)) % 289
        (r - r / 17) % 17 ≤ 2).card = 32 := by decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
/-- For valuation at least eight, an additional length test uses 257. -/
theorem seven_times_two_pow_mod_two_fifty_seven {v N k : ℕ} (hv : 8 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    let r := (8 * 2 ^ (v % 4112) + (3 - k % 2)) % 66049
    (r - r / 257) % 257 ≤ 2 :=
  seven_times_two_pow_prime_test (by omega) hN hk hs (by decide : Nat.Prime 257)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv) 7) (by decide : 2 ^ 4112 ≡ 1 [MOD 257 * 257])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 5000 in
/-- Exactly 64 valuation residues pass the necessary test for 257
with at least one starting parity. -/
theorem seven_times_two_pow_mod_two_fifty_seven_residue_count :
    ((range 4112).filter fun a =>
      ∃ b : Fin 2, let r := (8 * 2 ^ a + (3 - b.val)) % 66049
        (r - r / 257) % 257 ≤ 2).card = 64 := by decide

private def blockLengthPass (j p a b : ℕ) : Prop :=
  let r := (8 * j * 2 ^ a + (3 - b)) % (p * p)
  (r - r / p) % p ≤ 2

private instance (j p a b : ℕ) : Decidable (blockLengthPass j p a b) := by
  unfold blockLengthPass
  infer_instance

private abbrev oneBlockLengthPass := blockLengthPass 1

/-- A residue modulo 69,904 is represented as its residue modulo 4,112
and a quotient between zero and sixteen. Both prime tests must allow
the same parity. -/
def blockJointResidues (j : ℕ) : Finset (ℕ × ℕ) :=
  (((range 4112).filter (fun a => ∃ b : Fin 2, blockLengthPass j 257 a b.val)) ×ˢ
    range 17).filter fun (a, q) =>
      ∃ b : Fin 2, blockLengthPass j 257 a b.val ∧
        blockLengthPass j 17 ((a + 4112 * q) % 136) b.val

def sevenJointResidues : Finset (ℕ × ℕ) := blockJointResidues 1

private theorem block_joint_residue {j v k : ℕ}
    (h257 : blockLengthPass j 257 (v % 4112) (k % 2))
    (h17 : blockLengthPass j 17 (v % 136) (k % 2)) :
    (v % 4112, v % 69904 / 4112) ∈ blockJointResidues j := by
  let b : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
  have hv17 : (v % 4112 + 4112 * (v % 69904 / 4112)) % 136 = v % 136 := by omega
  have hlarge : blockLengthPass j 257 (v % 4112) b.val := h257
  have hsmall : blockLengthPass j 17 (v % 136) b.val := h17
  simp only [blockJointResidues, mem_filter, mem_product, mem_range]
  exact ⟨⟨⟨Nat.mod_lt _ (by decide), ⟨b, hlarge⟩⟩, by omega⟩,
    ⟨b, hlarge, hv17.symm ▸ hsmall⟩⟩

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
private theorem one_block_joint_residue {v k : ℕ}
    (h257 : oneBlockLengthPass 257 (v % 4112) (k % 2))
    (h17 : oneBlockLengthPass 17 (v % 136) (k % 2)) :
    (v % 4112, v % 69904 / 4112) ∈ sevenJointResidues := by
  change _ ∈ blockJointResidues 1
  exact block_joint_residue (j := 1) (v := v) (k := k) h257 h17

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
theorem seven_times_two_pow_joint_residue {v N k : ℕ} (hv : 8 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) :
    (v % 4112, v % 69904 / 4112) ∈ sevenJointResidues := by
  have h257 : oneBlockLengthPass 257 (v % 4112) (k % 2) :=
    seven_times_two_pow_mod_two_fifty_seven hv hN hk hs
  have h17 : oneBlockLengthPass 17 (v % 136) (k % 2) :=
    seven_times_two_pow_mod_seventeen (by omega) hN hk hs
  exact one_block_joint_residue (v := v) (k := k) h257 h17

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 5000 in
/-- The two tests leave 224 residue classes out of their common period. -/
theorem seven_joint_residue_count : sevenJointResidues.card = 224 := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 5000 in
private theorem seven_joint_residues_below_2029 :
    sevenJointResidues.filter (fun (a, q) => a + 4112 * q < 2029) = ∅ := by decide

private theorem no_exponent_fourteen_in_window :
    ∀ (N k : Fin 35), 3 ≤ N.val → (∑ i ∈ Ico k.val N.val, i ^ 14) ≠ N.val ^ 14 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
/-- A witness with odd part seven must have valuation at least 2029. -/
theorem seven_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) : 2029 ≤ v := by
  by_contra! hlt
  by_cases hv8 : 8 ≤ v
  · have hm : (v % 4112, v % 69904 / 4112) ∈ sevenJointResidues :=
      seven_times_two_pow_joint_residue hv8 hN hk hs
    have hr : v % 4112 + 4112 * (v % 69904 / 4112) < 2029 := by omega
    have hmem : (v % 4112, v % 69904 / 4112) ∈
        sevenJointResidues.filter (fun (a, q) => a + 4112 * q < 2029) := mem_filter.mpr ⟨hm, hr⟩
    rw [seven_joint_residues_below_2029] at hmem
    exact notMem_empty _ hmem
  by_cases hv4 : 4 ≤ v
  · have h := seven_times_two_pow_mod_seventeen hv4 hN hk hs
    dsimp at h
    have hb := Nat.mod_lt k (by decide : 0 < 2)
    generalize k % 2 = b at hb h
    interval_cases v <;> interval_cases b <;> norm_num at h
  by_cases hv2 : 2 ≤ v
  · have h := seven_times_two_pow_valuation_exclusions hv2 hN hk hs
    interval_cases v <;> norm_num at h
  have hv1 : v = 1 := by omega
  have hu := (witness_endpoint_window (by rw [hv1]; decide) hN hk hs).2
  obtain ⟨_, hk2⟩ := mem_Icc.mp hk
  rw [hv1] at hs hu
  norm_num at hs hu
  exact no_exponent_fourteen_in_window ⟨N, by omega⟩ ⟨k, by omega⟩ hN hs

private theorem two_pow_linear_mod {m period c : ℕ} (v : ℕ)
    (hb : 2 ^ period ≡ 1 + c [MOD m]) (hz : c ^ 2 % m = 0) :
    2 ^ v ≡ 2 ^ (v % period) * (1 + c * (v / period)) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hb' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb
  have hz' := (ZMod.natCast_eq_zero_iff (c ^ 2) m).mpr (Nat.dvd_of_mod_eq_zero hz)
  push_cast at hb' hz' ⊢
  change (2 : ZMod m) ^ v = 2 ^ (v % period) * (1 + (c : ZMod m) * ↑(v / period))
  conv_lhs => rw [← Nat.mod_add_div v period]
  rw [pow_add, pow_mul]
  congr 1
  generalize v / period = q
  rw [hb']
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (q : ZMod m) * hz'

private theorem two_pow_65537_square (v : ℕ) :
    2 ^ v ≡ 2 ^ (v % 32) * (1 + 4294967295 * (v / 32)) [MOD 4295098369] :=
  two_pow_linear_mod v (by decide : 2 ^ 32 ≡ 1 + 4294967295 [MOD 4295098369]) (by decide)

private def blockLengthPass65537 (j v b : ℕ) : Prop :=
  let r := (8 * j * 2 ^ (v % 32) * (1 + 4294967295 * (v / 32)) + (3 - b)) % 4295098369
  (r - r / 65537) % 65537 ≤ 2

private instance (j v b : ℕ) : Decidable (blockLengthPass65537 j v b) := by
  unfold blockLengthPass65537
  infer_instance

private theorem block_mod_65537 {j n v N k : ℕ} (hn : 0 < n) (hd : 65536 ∣ n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * j * 2 ^ v + 3 - k % 2) :
    blockLengthPass65537 j v (k % 2) := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hp : Nat.Prime 65537 := by norm_num
  have hcount := prime_suffix_count_mod_le_two hp hn hd (by omega) (by omega) hs
  rw [prefix_count_mod_square hp.pos] at hcount
  have hsum : N - k = 8 * j * 2 ^ v + (3 - k % 2) := by omega
  have hmod := ((two_pow_65537_square v).mul_left (8 * j)).add_right (3 - k % 2)
  change (8 * j * 2 ^ v + (3 - k % 2)) % (65537 * 65537) =
    (8 * j * (2 ^ (v % 32) * (1 + 4294967295 * (v / 32))) + (3 - k % 2)) %
      (65537 * 65537) at hmod
  rw [hsum, hmod, ← mul_assoc] at hcount
  exact hcount

private def blockEarlyResidues (j limit : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (blockJointResidues j ×ˢ range ((limit + 69903) / 69904)).filter fun ((a, q), t) =>
    let v := a + 4112 * q + 69904 * t
    v < limit ∧ ∃ b : Fin 2, blockLengthPass j 257 a b.val ∧
      blockLengthPass j 17 (v % 136) b.val ∧ blockLengthPass65537 j v b.val ∧
        (8 * j * 2 ^ (v % 20) + (3 - b.val)) % 25 ∉
          ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 5000 in
private theorem seven_early_residues_empty : blockEarlyResidues 1 1056773 = ∅ := by decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
private theorem block_early_residue {j limit n v N k : ℕ} (hn : 0 < n) (hd : 65536 ∣ n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * j * 2 ^ v + 3 - k % 2)
    (hlt : v < limit) : ((v % 4112, v % 69904 / 4112), v / 69904) ∈ blockEarlyResidues j limit := by
  have h257 : blockLengthPass j 257 (v % 4112) (k % 2) :=
    block_prime_test hn hN hk hs hlen (by decide : Nat.Prime 257)
      ((by decide : 256 ∣ 65536).trans hd)
      (by decide : 2 ^ 4112 ≡ 1 [MOD 257 * 257])
  have h17 : blockLengthPass j 17 (v % 136) (k % 2) :=
    block_prime_test hn hN hk hs hlen (by decide : Nat.Prime 17)
      ((by decide : 16 ∣ 65536).trans hd)
      (by decide : 2 ^ 136 ≡ 1 [MOD 17 * 17])
  have hj : (v % 4112, v % 69904 / 4112) ∈ blockJointResidues j :=
    block_joint_residue h257 h17
  have h65537 := block_mod_65537 hn hd hN hk hs hlen
  have h4 : 4 ∣ n := (by decide : 4 ∣ 65536).trans hd
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have h5 := suffix_length_exclusions_mod_twenty_five hn h4
    (by omega) (by omega) hs
  rw [block_length_mod hlen (by decide : 2 ^ 20 ≡ 1 [MOD 25])] at h5
  let b : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
  have hvdecomp : v % 4112 + 4112 * (v % 69904 / 4112) + 69904 * (v / 69904) = v := by
    omega
  simp only [blockEarlyResidues, mem_filter, mem_product, mem_range, hvdecomp]
  exact ⟨⟨hj, by omega⟩, hlt, ⟨b, h257, h17, h65537, h5⟩⟩

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
private theorem block_valuation_lower {j limit n v N k : ℕ} (hn : 0 < n) (hd : 65536 ∣ n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * j * 2 ^ v + 3 - k % 2)
    (hempty : blockEarlyResidues j limit = ∅) : limit ≤ v := by
  by_contra! hlt
  have hm := block_early_residue hn hd hN hk hs hlen hlt
  rw [hempty] at hm
  exact notMem_empty _ hm

private theorem one_block_valuation_lower {n v N k : ℕ} (hn : 0 < n) (hd : 65536 ∣ n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v + 3 - k % 2) : 1056773 ≤ v :=
  block_valuation_lower (j := 1) hn hd hN hk hs (by simpa only [mul_one] using hlen)
    seven_early_residues_empty

/-- Four prime-square tests give a valuation lower bound above one million. -/
theorem seven_times_two_pow_valuation_lower_65537 {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (7 * 2 ^ v)) = N ^ (7 * 2 ^ v)) : 1056773 ≤ v := by
  have hv16 : 16 ≤ v := by
    have := seven_times_two_pow_valuation_lower hv hN hk hs
    omega
  exact one_block_valuation_lower (by positivity)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 7) hN hk hs
    (seven_times_two_pow_length hv hN hk hs)

/-- For odd part nine, valuation at least two still forces exactly one
dyadic block of odd bases. -/
theorem nine_times_two_pow_length {v N k : ℕ} (hv : 2 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) :
    N - k = 8 * 2 ^ v + 3 - k % 2 := by
  have hpow : 4 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv
  have hn : 3 < 9 * 2 ^ v := by omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 (9 * 2 ^ v) = v := by
    rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
    simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 9)]
  exact one_dyadic_block_length hn hN hk hs hval (by omega)

private theorem no_exponent_eighteen_in_window :
    ∀ (N k : Fin 40), 3 ≤ N.val → (∑ i ∈ Ico k.val N.val, i ^ 18) ≠ N.val ^ 18 := by
  decide +kernel

/-- The two primes 7 and 19 rule out every small valuation for odd part nine. -/
theorem nine_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) : 29 ≤ v := by
  by_contra! hlt
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  by_cases hv2 : 2 ≤ v
  · have hd : 18 ∣ 9 * 2 ^ v := by
      have h := pow_dvd_pow 2 (show 1 ≤ v by omega)
      exact Nat.mul_dvd_mul_left 9 h
    have h7 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 7) (by positivity)
      ((by decide : 6 ∣ 18).trans hd) (by omega) (by omega) hs
    have h19 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 19) (by positivity)
      hd (by omega) (by omega) hs
    rw [prefix_count_mod_square (by decide : 0 < 7)] at h7
    rw [prefix_count_mod_square (by decide : 0 < 19)] at h19
    have hlen := nine_times_two_pow_length hv2 hN hk hs
    have hsum : N - k = 8 * 2 ^ v + (3 - k % 2) := by omega
    rw [hsum] at h7 h19
    have htable : ∀ a : Fin 29, ∀ b : Fin 2, 2 ≤ a.val →
        ¬ (oneBlockLengthPass 7 a.val b.val ∧ oneBlockLengthPass 19 a.val b.val) := by decide
    exact htable ⟨v, hlt⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv2 ⟨h7, h19⟩
  have hv1 : v = 1 := by omega
  have hu := (witness_endpoint_window (by rw [hv1]; decide) hN hk hs).2
  rw [hv1] at hs hu
  norm_num at hs hu
  exact no_exponent_eighteen_in_window ⟨N, by omega⟩ ⟨k, by omega⟩ hN hs

private def nineSmallPrimeTests (v b : ℕ) : Prop :=
  oneBlockLengthPass 7 (v % 21) b ∧ oneBlockLengthPass 19 (v % 342) b ∧
    oneBlockLengthPass 73 (v % 657) b

private instance (v b : ℕ) : Decidable (nineSmallPrimeTests v b) := by
  unfold nineSmallPrimeTests
  infer_instance

private def nineEarlyResidues : Finset (ℕ × ℕ) :=
    sevenJointResidues.filter (fun (a, q) =>
      let v := a + 4112 * q
      v < 12202 ∧ ∃ b : Fin 2, oneBlockLengthPass 257 a b.val ∧
        oneBlockLengthPass 17 (v % 136) b.val ∧ nineSmallPrimeTests v b.val)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 5000 in
private theorem nine_early_residues_empty : nineEarlyResidues = ∅ := by decide

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
private theorem nine_block_prime_tests {v N k : ℕ} (hv29 : 29 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) :
    oneBlockLengthPass 17 (v % 136) (k % 2) ∧
      oneBlockLengthPass 257 (v % 4112) (k % 2) ∧ nineSmallPrimeTests v (k % 2) := by
  have hlen := nine_times_two_pow_length (by omega) hN hk hs
  have hn : 0 < 9 * 2 ^ v := by positivity
  have test {p period : ℕ} (hp : p.Prime) (hd : p - 1 ∣ 9 * 2 ^ v)
      (hperiod : 2 ^ period ≡ 1 [MOD p * p]) :
      oneBlockLengthPass p (v % period) (k % 2) :=
    one_block_prime_test hn hN hk hs hlen hp hd hperiod
  have h18 : 18 ∣ 9 * 2 ^ v := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 2 (by omega : 1 ≤ v))
  have h7 := test (by decide : Nat.Prime 7) ((by decide : 6 ∣ 18).trans h18)
    (by decide : 2 ^ 21 ≡ 1 [MOD 7 * 7])
  have h19 := test (by decide : Nat.Prime 19) h18
    (by decide : 2 ^ 342 ≡ 1 [MOD 19 * 19])
  have h73 := test (by decide : Nat.Prime 73)
    (Nat.mul_dvd_mul_left 9 (pow_dvd_pow 2 (by omega : 3 ≤ v)))
    (by decide : 2 ^ 657 ≡ 1 [MOD 73 * 73])
  have h17 := test (by decide : Nat.Prime 17)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 4 ≤ v)) 9)
    (by decide : 2 ^ 136 ≡ 1 [MOD 17 * 17])
  have h257 := test (by decide : Nat.Prime 257)
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 8 ≤ v)) 9)
    (by decide : 2 ^ 4112 ≡ 1 [MOD 257 * 257])
  exact ⟨h17, h257, h7, h19, h73⟩

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
/-- Five prime-square tests rule out odd part nine below valuation 12,202. -/
theorem nine_times_two_pow_valuation_lower_prime_squares {v N k : ℕ}
    (hv : 0 < v) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) : 12202 ≤ v := by
  by_contra! hlt
  have hv29 := nine_times_two_pow_valuation_lower hv hN hk hs
  obtain ⟨h17, h257, hsmall⟩ := nine_block_prime_tests hv29 hN hk hs
  have hj : (v % 4112, v / 4112) ∈ sevenJointResidues := by
    have := one_block_joint_residue h257 h17
    simpa only [Nat.mod_eq_of_lt (by omega : v < 69904)] using this
  have hm : (v % 4112, v / 4112) ∈ nineEarlyResidues := by
    simp only [nineEarlyResidues, mem_filter, Nat.mod_add_div]
    exact ⟨hj, hlt, ⟨⟨k % 2, Nat.mod_lt _ (by decide)⟩, h257, h17, hsmall⟩⟩
  rw [nine_early_residues_empty] at hm
  exact notMem_empty _ hm

private def nineLengthPass577 (v b : ℕ) : Prop :=
  let r := (8 * 2 ^ (v % 144) * (1 + 65201 * (v / 144)) + (3 - b)) % 332929
  (r - r / 577) % 577 ≤ 2

private instance (v b : ℕ) : Decidable (nineLengthPass577 v b) := by
  unfold nineLengthPass577
  infer_instance

private theorem nine_times_two_pow_mod_577 {v N k : ℕ} (hv : 6 ≤ v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) :
    nineLengthPass577 v (k % 2) := by
  have hd : 577 - 1 ∣ 9 * 2 ^ v := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 2 hv)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hp : Nat.Prime 577 := by norm_num
  have hcount := prime_suffix_count_mod_le_two hp (by positivity) hd (by omega) (by omega) hs
  rw [prefix_count_mod_square hp.pos] at hcount
  have hlen := nine_times_two_pow_length (by omega) hN hk hs
  have hsum : N - k = 8 * 2 ^ v + (3 - k % 2) := by omega
  have hpow := two_pow_linear_mod v (by decide : 2 ^ 144 ≡ 1 + 65201 [MOD 332929])
    (by decide)
  have hmod := (hpow.mul_left 8).add_right (3 - k % 2)
  change (8 * 2 ^ v + (3 - k % 2)) % (577 * 577) =
    (8 * (2 ^ (v % 144) * (1 + 65201 * (v / 144))) + (3 - k % 2)) % (577 * 577) at hmod
  rw [hsum, hmod, ← mul_assoc] at hcount
  exact hcount

private def jointParityResidues : Finset ((ℕ × ℕ) × Fin 2) :=
  (sevenJointResidues ×ˢ univ).filter fun ((a, q), b) =>
    oneBlockLengthPass 257 a b.val ∧ oneBlockLengthPass 17 ((a + 4112 * q) % 136) b.val

private def nineEarlyResidues577 : Finset ((ℕ × ℕ) × Fin 2) :=
  jointParityResidues.filter fun ((a, q), b) =>
    ∃ t : Fin 59,
      let v := a + 4112 * q + 69904 * t.val
      v < 4103257 ∧ nineSmallPrimeTests v b.val ∧ nineLengthPass577 v b.val

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 5000 in
private theorem nine_early_residues_577_empty : nineEarlyResidues577 = ∅ := by decide +kernel

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
/-- The extra prime 577 raises the valuation lower bound above four million. -/
theorem nine_times_two_pow_valuation_lower_577 {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (9 * 2 ^ v)) = N ^ (9 * 2 ^ v)) : 4103257 ≤ v := by
  by_contra! hlt
  have hv29 := nine_times_two_pow_valuation_lower hv hN hk hs
  obtain ⟨h17, h257, hsmall⟩ := nine_block_prime_tests hv29 hN hk hs
  have hj : (v % 4112, v % 69904 / 4112) ∈ sevenJointResidues :=
    one_block_joint_residue h257 h17
  have h577 := nine_times_two_pow_mod_577 (by omega) hN hk hs
  have hvdecomp : v % 4112 + 4112 * (v % 69904 / 4112) + 69904 * (v / 69904) = v := by
    omega
  let b : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
  let t : Fin 59 := ⟨v / 69904, by omega⟩
  have hv17 : (v % 4112 + 4112 * (v % 69904 / 4112)) % 136 = v % 136 := by omega
  have hp : ((v % 4112, v % 69904 / 4112), b) ∈ jointParityResidues := by
    simp only [jointParityResidues, mem_filter, mem_product, mem_univ, and_true, hv17]
    exact ⟨hj, h257, h17⟩
  have hm : ((v % 4112, v % 69904 / 4112), b) ∈ nineEarlyResidues577 := by
    apply mem_filter.mpr
    refine ⟨hp, t, ?_⟩
    change v % 4112 + 4112 * (v % 69904 / 4112) + 69904 * (v / 69904) < 4103257 ∧ _
    rw [hvdecomp]
    exact ⟨hlt, hsmall, h577⟩
  rw [nine_early_residues_577_empty] at hm
  exact notMem_empty _ hm

/-- Prime 23 handles the small valuations for odd part eleven. For
larger valuations the endpoint bound forces one dyadic block and the
same four-prime certificate as for odd part seven applies. -/
theorem eleven_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (11 * 2 ^ v)) = N ^ (11 * 2 ^ v)) : 1056773 ≤ v := by
  have hpow : 2 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v by omega)
  have hn : 3 < 11 * 2 ^ v := by omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 (11 * 2 ^ v) = v := by
    rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
    simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 11)]
  by_cases hv16 : 16 ≤ v
  · have hbig : 128 ≤ (2 : ℕ) ^ v := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ v by omega)
    exact one_block_valuation_lower (by positivity)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 11) hN hk hs
      (one_dyadic_block_length hn hN hk hs hval (by omega))
  exfalso
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  rw [hval, pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hu := (witness_endpoint_window hn hN hk hs).2
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hj2 : j ≤ 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (8 * 2 ^ v) (show 3 ≤ j by omega)
    rw [show (8 * 2 ^ v) * 3 = 24 * 2 ^ v by ring] at hmul
    omega
  have hd : 23 - 1 ∣ 11 * 2 ^ v :=
    Nat.mul_dvd_mul_left 11 (pow_dvd_pow 2 (show 1 ≤ v by omega))
  have h23 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 23) (by positivity)
    hd (by omega) (by omega) hs
  rw [hlen] at h23
  have htable : ∀ a : Fin 16, ∀ b : Fin 3, ∀ c : Fin 2, 0 < a.val → 0 < b.val →
      let L := 8 * 2 ^ a.val * b.val + 3 - c.val
      2 < (L - L / 23) % 23 := by decide
  exact (not_lt_of_ge h23) (htable ⟨v, by omega⟩ ⟨j, by omega⟩
    ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv hj)

private theorem witness_exponent_decomposition {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    Even n ∧ 0 < padicValNat 2 n ∧ Odd (ordCompl[2] n) ∧
      n = (ordCompl[2] n) * 2 ^ padicValNat 2 n := by
  let d := ordCompl[2] n
  let v := padicValNat 2 n
  have he := OMA.R_OeisA230718_conjecture_R1_H1_R1_H2_R1.exponent_even hn hN hk hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : 0 < v := one_le_padicValNat_of_dvd (by omega : n ≠ 0) he.two_dvd
  have hodd : Odd d := Nat.not_even_iff_odd.mp
    (fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega : n ≠ 0) h.two_dvd)
  have heq : n = d * 2 ^ v := by
    have hh := Nat.ordProj_mul_ordCompl_eq_self n 2
    change 2 ^ n.factorization 2 * d = n at hh
    rw [n.factorization_def Nat.prime_two, mul_comm] at hh
    exact hh.symm
  exact ⟨he, hv, hodd, heq⟩

/-- Every witness has odd part at least thirteen or valuation at
least 1,056,773. -/
theorem witness_odd_part_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    13 ≤ ordCompl[2] n ∨ 1056773 ≤ padicValNat 2 n := by
  obtain ⟨he, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  let d := ordCompl[2] n
  let v := padicValNat 2 n
  change n = d * 2 ^ v at heq
  have hgt : 3 < d := by
    have hb := OMA.R_OeisA230718_conjecture_R1_H1_R4.even_exponent_bound
      (by omega : 4 ≤ n) he hN hk (witness_last_pair hN hk hs) hs
    change 3 * 2 ^ v < n at hb
    rw [heq] at hb
    by_contra! h
    exact (not_le_of_gt hb) (Nat.mul_le_mul_right _ h)
  change 13 ≤ d ∨ 1056773 ≤ v
  by_cases hd : 13 ≤ d
  · exact Or.inl hd
  right
  have hcases : d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 := by
    have := Nat.odd_iff.mp hodd
    omega
  rw [heq] at hs
  rcases hcases with h | h | h | h <;> rw [h] at hs
  · exact (no_exponent_five_times_two_pow hv hN hk hs).elim
  · exact seven_times_two_pow_valuation_lower_65537 hv hN hk hs
  · have := nine_times_two_pow_valuation_lower_577 hv hN hk hs
    omega
  · exact eleven_times_two_pow_valuation_lower hv hN hk hs

private theorem two_dyadic_block_valuation_lower {n v j N k : ℕ}
    (hn : 0 < n) (hd : 65536 ∣ n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v * j + 3 - k % 2)
    (hj : 0 < j) (hj2 : j ≤ 2) : 1056772 ≤ v := by
  rcases (show j = 1 ∨ j = 2 by omega) with h | h
  · rw [h, mul_one] at hlen
    have := one_block_valuation_lower hn hd hN hk hs hlen
    omega
  · rw [h, show 8 * 2 ^ v * 2 = 8 * 2 ^ (v + 1) by rw [pow_succ]; ring] at hlen
    have := one_block_valuation_lower hn hd hN hk hs hlen
    omega

private theorem dyadic_block_count_le {n v j N k b : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v * j + 3 - k % 2)
    (hcap : 10000 * n + 97034 ≤ 6931 * (8 * 2 ^ v * (b + 1) + 3)) : j ≤ b := by
  have hu := (witness_endpoint_window hn hN hk hs).2
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  by_contra! h
  have hmul := Nat.mul_le_mul_left (8 * 2 ^ v) (show b + 1 ≤ j by omega)
  omega

private theorem no_exponent_twenty_six_in_window :
    ∀ (N k : Fin 52), 3 ≤ N.val → (∑ i ∈ Ico k.val N.val, i ^ 26) ≠ N.val ^ 26 := by
  decide +kernel

/-- For odd part thirteen, both possible dyadic block counts lead to
the same residue certificate with an offset of at most one in the valuation. -/
theorem thirteen_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (13 * 2 ^ v)) = N ^ (13 * 2 ^ v)) : 1056772 ≤ v := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  by_cases hv2 : 2 ≤ v
  · have hpow : 4 ≤ (2 : ℕ) ^ v := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv2
    have hn : 3 < 13 * 2 ^ v := by omega
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval : padicValNat 2 (13 * 2 ^ v) = v := by
      rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
      simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 13)]
    obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
    rw [hval, pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
    have hj2 : j ≤ 2 := dyadic_block_count_le hn hN hk hs hlen (by omega)
    by_cases hv16 : 16 ≤ v
    · have hd : 65536 ∣ 13 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 13
      exact two_dyadic_block_valuation_lower (by positivity) hd hN hk hs hlen hj hj2
    exfalso
    have h53 : 53 - 1 ∣ 13 * 2 ^ v := Nat.mul_dvd_mul_left 13 (pow_dvd_pow 2 hv2)
    have hcount53 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 53)
      (by positivity) h53 (by omega) (by omega) hs
    have hcount17 (hv4 : 4 ≤ v) :
        ((N - k) - (N - k) / 17) % 17 ≤ 2 :=
      prime_suffix_count_mod_le_two (by decide : Nat.Prime 17) (by positivity)
        (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv4) 13) (by omega) (by omega) hs
    rw [hlen] at hcount53 hcount17
    have htable : ∀ a : Fin 16, ∀ b : Fin 3, ∀ c : Fin 2, 2 ≤ a.val → 0 < b.val →
        let L := 8 * 2 ^ a.val * b.val + 3 - c.val
        (L - L / 53) % 53 ≤ 2 → (4 ≤ a.val → (L - L / 17) % 17 ≤ 2) → False := by decide
    exact htable ⟨v, by omega⟩ ⟨j, by omega⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩
      hv2 hj hcount53 hcount17
  have hv1 : v = 1 := by omega
  have hu := (witness_endpoint_window (by rw [hv1]; decide) hN hk hs).2
  rw [hv1] at hs hu
  norm_num at hs hu
  exact (no_exponent_twenty_six_in_window ⟨N, by omega⟩ ⟨k, by omega⟩ hN hs).elim

/-- Below valuation 1,056,772, the odd part of every witness is at least fifteen. -/
theorem witness_odd_part_fifteen_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    15 ≤ ordCompl[2] n ∨ 1056772 ≤ padicValNat 2 n := by
  rcases witness_odd_part_or_large_valuation hn hN hk hs with hlow | hval
  · by_cases h : 15 ≤ ordCompl[2] n
    · exact Or.inl h
    · obtain ⟨_, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
      have hpart : ordCompl[2] n = 13 := by
        have := Nat.odd_iff.mp hodd
        omega
      rw [hpart] at heq
      rw [heq] at hs
      exact Or.inr (thirteen_times_two_pow_valuation_lower hv hN hk hs)
  · exact Or.inr (by omega)

/-- Prime-square tests for 5, 11 and 31 handle the small valuations for
odd part fifteen. At large valuations only one or two blocks can fit. -/
theorem fifteen_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (15 * 2 ^ v)) = N ^ (15 * 2 ^ v)) : 1056772 ≤ v := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hpow : 2 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v by omega)
  have hn : 3 < 15 * 2 ^ v := by omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 (15 * 2 ^ v) = v := by
    rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
    simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 15)]
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  rw [hval, pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj3 : j ≤ 3 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  have hj2 (hv3 : 3 ≤ v) : j ≤ 2 := by
    have hpow8 : 8 ≤ (2 : ℕ) ^ v := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv3
    exact dyadic_block_count_le hn hN hk hs hlen (by omega)
  by_cases hv16 : 16 ≤ v
  · have hd : 65536 ∣ 15 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 15
    exact two_dyadic_block_valuation_lower (by positivity) hd hN hk hs hlen hj (hj2 (by omega))
  exfalso
  have hd : 30 ∣ 15 * 2 ^ v := Nat.mul_dvd_mul_left 15 (pow_dvd_pow 2 (show 1 ≤ v by omega))
  have hcount31 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 31)
    (by positivity) hd (by omega) (by omega) hs
  have hcount11 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 11)
    (by positivity) ((by decide : 10 ∣ 30).trans hd) (by omega) (by omega) hs
  have hcount5 (hv2 : 2 ≤ v) : ((N - k) - (N - k) / 5) % 5 ≤ 2 :=
    prime_suffix_count_mod_le_two (by decide : Nat.Prime 5) (by positivity)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv2) 15) (by omega) (by omega) hs
  rw [hlen] at hcount31 hcount11 hcount5
  have htable : ∀ a : Fin 16, ∀ b : Fin 4, ∀ c : Fin 2, 0 < a.val → 0 < b.val →
      (3 ≤ a.val → b.val ≤ 2) →
      let L := 8 * 2 ^ a.val * b.val + 3 - c.val
      (L - L / 31) % 31 ≤ 2 → (L - L / 11) % 11 ≤ 2 →
        (2 ≤ a.val → (L - L / 5) % 5 ≤ 2) → False := by decide
  exact htable ⟨v, by omega⟩ ⟨j, by omega⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩
    hv hj hj2 hcount31 hcount11 hcount5

/-- Below valuation 1,056,772, the odd part of every witness is at least seventeen. -/
theorem witness_odd_part_seventeen_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    17 ≤ ordCompl[2] n ∨ 1056772 ≤ padicValNat 2 n := by
  rcases witness_odd_part_fifteen_or_large_valuation hn hN hk hs with hlow | hval
  · by_cases h : 17 ≤ ordCompl[2] n
    · exact Or.inl h
    · obtain ⟨_, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
      have hpart : ordCompl[2] n = 15 := by
        have := Nat.odd_iff.mp hodd
        omega
      rw [hpart] at heq
      rw [heq] at hs
      exact Or.inr (fifteen_times_two_pow_valuation_lower hv hN hk hs)
  · exact Or.inr hval

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 5000 in
private theorem three_block_early_residues_empty : blockEarlyResidues 3 1056773 = ∅ := by decide +kernel

private theorem no_exponent_thirty_four_in_window :
    ∀ (N k : Fin 64), 3 ≤ N.val → (∑ i ∈ Ico k.val N.val, i ^ 34) ≠ N.val ^ 34 := by
  decide +kernel

private theorem no_exponent_sixty_eight_length_ninety_nine :
    ∀ N : Fin 113, 100 ≤ N.val → (∑ i ∈ Ico (N.val - 99) N.val, i ^ 68) ≠ N.val ^ 68 := by
  decide +kernel

/-- Odd part seventeen permits up to three dyadic blocks. Separate
prime-square certificates cover the one-or-two and three-block cases. -/
theorem seventeen_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (17 * 2 ^ v)) = N ^ (17 * 2 ^ v)) : 1056772 ≤ v := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  by_cases hv2 : 2 ≤ v
  · have hpow : 4 ≤ (2 : ℕ) ^ v := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv2
    have hn : 3 < 17 * 2 ^ v := by omega
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval : padicValNat 2 (17 * 2 ^ v) = v := by
      rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
      simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 17)]
    obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
    rw [hval, pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
    have hj3 : j ≤ 3 := dyadic_block_count_le hn hN hk hs hlen (by omega)
    by_cases hv16 : 16 ≤ v
    · have hd : 65536 ∣ 17 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 17
      by_cases hj2 : j ≤ 2
      · exact two_dyadic_block_valuation_lower (by positivity) hd hN hk hs hlen hj hj2
      · have h3 : j = 3 := by omega
        have hlength : N - k = 8 * 3 * 2 ^ v + 3 - k % 2 := by
          rw [hlen, h3, show 8 * 2 ^ v * 3 = 8 * 3 * 2 ^ v by ring]
        have := block_valuation_lower (by positivity) hd hN hk hs hlength
          three_block_early_residues_empty
        omega
    exfalso
    have hcount5 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 5) (by positivity)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv2) 17) (by omega) (by omega) hs
    have hcount17 (hv4 : 4 ≤ v) : ((N - k) - (N - k) / 17) % 17 ≤ 2 :=
      prime_suffix_count_mod_le_two (by decide : Nat.Prime 17) (by positivity)
        (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv4) 17) (by omega) (by omega) hs
    have hcount137 (hv3 : 3 ≤ v) : ((N - k) - (N - k) / 137) % 137 ≤ 2 :=
      prime_suffix_count_mod_le_two (by decide : Nat.Prime 137) (by positivity)
        (Nat.mul_dvd_mul_left 17 (pow_dvd_pow 2 hv3)) (by omega) (by omega) hs
    have heven : Even (17 * 2 ^ v) :=
      (even_iff_two_dvd.mpr (dvd_pow_self 2 hv.ne')).mul_left 17
    have h9 := suffix_length_not_three_or_five (by positivity) heven (by omega) (by omega) hs
    rw [hlen] at hcount5 hcount17 hcount137 h9
    have htable : ∀ a : Fin 16, ∀ b : Fin 4, ∀ c : Fin 2, 2 ≤ a.val → 0 < b.val →
        let L := 8 * 2 ^ a.val * b.val + 3 - c.val
        (L - L / 5) % 5 ≤ 2 → (4 ≤ a.val → (L - L / 17) % 17 ≤ 2) →
        (3 ≤ a.val → (L - L / 137) % 137 ≤ 2) →
        (L % 9 ≠ 3 ∧ L % 9 ≠ 5) → a.val = 2 ∧ L = 99 := by decide
    obtain ⟨hv_eq, h99⟩ := htable ⟨v, by omega⟩ ⟨j, by omega⟩
      ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv2 hj hcount5 hcount17 hcount137 h9
    change v = 2 at hv_eq
    change 8 * 2 ^ v * j + 3 - k % 2 = 99 at h99
    have hu := (witness_endpoint_window hn hN hk hs).2
    rw [hv_eq] at hs hu
    norm_num at hs hu
    have hstart : N - 99 = k := by omega
    have hN100 : 100 ≤ N := by omega
    exact no_exponent_sixty_eight_length_ninety_nine ⟨N, by omega⟩ hN100
      (by change (∑ i ∈ Ico (N - 99) N, i ^ 68) = N ^ 68; rwa [hstart])
  have hv1 : v = 1 := by omega
  have hu := (witness_endpoint_window (by rw [hv1]; decide) hN hk hs).2
  rw [hv1] at hs hu
  norm_num at hs hu
  exact (no_exponent_thirty_four_in_window ⟨N, by omega⟩ ⟨k, by omega⟩ hN hs).elim

/-- Below valuation 1,056,772, the odd part of every witness is at least nineteen. -/
theorem witness_odd_part_nineteen_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    19 ≤ ordCompl[2] n ∨ 1056772 ≤ padicValNat 2 n := by
  rcases witness_odd_part_seventeen_or_large_valuation hn hN hk hs with hlow | hval
  · by_cases h : 19 ≤ ordCompl[2] n
    · exact Or.inl h
    · obtain ⟨_, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
      have hpart : ordCompl[2] n = 17 := by
        have := Nat.odd_iff.mp hodd
        omega
      rw [hpart] at heq
      rw [heq] at hs
      exact Or.inr (seventeen_times_two_pow_valuation_lower hv hN hk hs)
  · exact Or.inr hval

private theorem no_exponent_thirty_eight_in_window :
    ∀ (N k : Fin 69), 3 ≤ N.val → (∑ i ∈ Ico k.val N.val, i ^ 38) ≠ N.val ^ 38 := by
  decide +kernel

private theorem no_exponent_seventy_six_length_ninety_nine :
    ∀ x : Fin 24, (∑ i ∈ Ico (x.val + 1) (x.val + 100), i ^ 76) ≠ (x.val + 100) ^ 76 := by
  decide +kernel

private theorem no_exponent_152_length_195 :
    ∀ x : Fin 38, (∑ i ∈ Ico (x.val + 1) (x.val + 196), i ^ 152) ≠ (x.val + 196) ^ 152 := by
  decide +kernel

/-- The three-block certificate also applies to odd part nineteen. -/
theorem nineteen_times_two_pow_valuation_lower {v N k : ℕ} (hv : 0 < v) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ (19 * 2 ^ v)) = N ^ (19 * 2 ^ v)) : 1056772 ≤ v := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  by_cases hv2 : 2 ≤ v
  · have hpow : 4 ≤ (2 : ℕ) ^ v := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv2
    have hn : 3 < 19 * 2 ^ v := by omega
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval : padicValNat 2 (19 * 2 ^ v) = v := by
      rw [padicValNat.mul (by decide) (by positivity), padicValNat.pow, padicValNat_self]
      simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 19)]
    obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
    rw [hval, pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
    have hj3 : j ≤ 3 := dyadic_block_count_le hn hN hk hs hlen (by omega)
    by_cases hv16 : 16 ≤ v
    · have hd : 65536 ∣ 19 * 2 ^ v := dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) 19
      by_cases hj2 : j ≤ 2
      · exact two_dyadic_block_valuation_lower (by positivity) hd hN hk hs hlen hj hj2
      · have h3 : j = 3 := by omega
        have hlength : N - k = 8 * 3 * 2 ^ v + 3 - k % 2 := by
          rw [hlen, h3, show 8 * 2 ^ v * 3 = 8 * 3 * 2 ^ v by ring]
        have := block_valuation_lower (by positivity) hd hN hk hs hlength
          three_block_early_residues_empty
        omega
    exfalso
    have hcount5 := prime_suffix_count_mod_le_two (by decide : Nat.Prime 5) (by positivity)
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv2) 19) (by omega) (by omega) hs
    have hcount17 (hv4 : 4 ≤ v) : ((N - k) - (N - k) / 17) % 17 ≤ 2 :=
      prime_suffix_count_mod_le_two (by decide : Nat.Prime 17) (by positivity)
        (dvd_mul_of_dvd_right (pow_dvd_pow 2 hv4) 19) (by omega) (by omega) hs
    have heven : Even (19 * 2 ^ v) :=
      (even_iff_two_dvd.mpr (dvd_pow_self 2 hv.ne')).mul_left 19
    have h9 := suffix_length_not_three_or_five (by positivity) heven (by omega) (by omega) hs
    rw [hlen] at hcount5 hcount17 h9
    have htable : ∀ a : Fin 16, ∀ b : Fin 4, ∀ c : Fin 2, 2 ≤ a.val → 0 < b.val →
        let L := 8 * 2 ^ a.val * b.val + 3 - c.val
        (L - L / 5) % 5 ≤ 2 → (4 ≤ a.val → (L - L / 17) % 17 ≤ 2) →
        (L % 9 ≠ 3 ∧ L % 9 ≠ 5) → (a.val = 2 ∧ L = 99) ∨ (a.val = 3 ∧ L = 195) := by decide
    have hc := htable ⟨v, by omega⟩ ⟨j, by omega⟩
      ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv2 hj hcount5 hcount17 h9
    have hu := (witness_endpoint_window hn hN hk hs).2
    rcases hc with ⟨hv_eq, h99⟩ | ⟨hv_eq, h195⟩
    · change v = 2 at hv_eq
      change 8 * 2 ^ v * j + 3 - k % 2 = 99 at h99
      rw [hv_eq] at hs hu
      norm_num at hs hu
      exact no_exponent_seventy_six_length_ninety_nine ⟨N - 100, by omega⟩ (by
        change (∑ i ∈ Ico (N - 100 + 1) (N - 100 + 100), i ^ 76) = (N - 100 + 100) ^ 76
        simpa only [show N - 100 + 1 = k by omega, show N - 100 + 100 = N by omega] using hs)
    · change v = 3 at hv_eq
      change 8 * 2 ^ v * j + 3 - k % 2 = 195 at h195
      rw [hv_eq] at hs hu
      norm_num at hs hu
      exact no_exponent_152_length_195 ⟨N - 196, by omega⟩ (by
        change (∑ i ∈ Ico (N - 196 + 1) (N - 196 + 196), i ^ 152) = (N - 196 + 196) ^ 152
        simpa only [show N - 196 + 1 = k by omega, show N - 196 + 196 = N by omega] using hs)
  have hv1 : v = 1 := by omega
  have hu := (witness_endpoint_window (by rw [hv1]; decide) hN hk hs).2
  rw [hv1] at hs hu
  norm_num at hs hu
  exact (no_exponent_thirty_eight_in_window ⟨N, by omega⟩ ⟨k, by omega⟩ hN hs).elim

/-- Below valuation 1,056,772, the odd part of every witness is at least twenty-one. -/
theorem witness_odd_part_twenty_one_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    21 ≤ ordCompl[2] n ∨ 1056772 ≤ padicValNat 2 n := by
  rcases witness_odd_part_nineteen_or_large_valuation hn hN hk hs with hlow | hval
  · by_cases h : 21 ≤ ordCompl[2] n
    · exact Or.inl h
    · obtain ⟨_, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
      have hpart : ordCompl[2] n = 19 := by
        have := Nat.odd_iff.mp hodd
        omega
      rw [hpart] at heq
      rw [heq] at hs
      exact Or.inr (nineteen_times_two_pow_valuation_lower hv hN hk hs)
  · exact Or.inr hval

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 5000 in
private theorem five_block_early_residues_empty : blockEarlyResidues 5 1056773 = ∅ := by decide +kernel

/-- Throughout the intermediate valuation range, any witness must have
odd part at least thirty-five. -/
theorem witness_odd_part_at_least_thirty_five {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hv16 : 16 ≤ padicValNat 2 n) (hvupper : padicValNat 2 n < 1056771) :
    35 ≤ ordCompl[2] n := by
  obtain ⟨_, _, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  let v := padicValNat 2 n
  let d := ordCompl[2] n
  change n = d * 2 ^ v at heq
  change 16 ≤ v at hv16
  change v < 1056771 at hvupper
  change 35 ≤ d
  by_contra! hsmall
  have hd33 : d ≤ 33 := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    omega
  have hnupper : n ≤ 33 * 2 ^ v := by
    rw [heq]
    exact Nat.mul_le_mul_right _ hd33
  have hdiv : 65536 ∣ n := by
    rw [heq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) d
  have hp : 128 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ v by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj5 : j ≤ 5 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  by_cases hj2 : j ≤ 2
  · have := two_dyadic_block_valuation_lower (by omega) hdiv hN hk hs hlen hj hj2
    omega
  rcases (show j = 3 ∨ j = 4 ∨ j = 5 by omega) with h3 | h4 | h5
  · have hlength : N - k = 8 * 3 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h3, show 8 * 2 ^ v * 3 = 8 * 3 * 2 ^ v by ring]
    have := block_valuation_lower (by omega) hdiv hN hk hs hlength
      three_block_early_residues_empty
    omega
  · rw [h4, show 8 * 2 ^ v * 4 = 8 * 2 ^ (v + 2) by rw [pow_add]; ring] at hlen
    have := one_block_valuation_lower (by omega) hdiv hN hk hs hlen
    omega

  · have hlength : N - k = 8 * 5 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h5, show 8 * 2 ^ v * 5 = 8 * 5 * 2 ^ v by ring]
    have := block_valuation_lower (by omega) hdiv hN hk hs hlength
      five_block_early_residues_empty
    omega

/-- Throughout the intermediate valuation range, any witness must have
odd part at least twenty-nine. -/
theorem witness_odd_part_at_least_twenty_nine {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hv16 : 16 ≤ padicValNat 2 n) (hvupper : padicValNat 2 n < 1056771) :
    29 ≤ ordCompl[2] n := by
  have := witness_odd_part_at_least_thirty_five hn hN hk hs hv16 hvupper
  omega

private def smallLengthPrimes : Fin 8 → ℕ := ![5, 7, 11, 17, 19, 43, 47, 101]

private theorem small_length_prime (i : Fin 8) : (smallLengthPrimes i).Prime := by
  fin_cases i <;> norm_num [smallLengthPrimes]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem small_odd_part_length_table :
    ∀ (d : Fin 4) (v : Fin 16) (j : Fin 6) (b : Fin 2), 0 < v.val → 0 < j.val →
      let n := (21 + 2 * d.val) * 2 ^ v.val
      let L := 8 * 2 ^ v.val * j.val + 3 - b.val
      6931 * (L + 1) < 10000 * n + 97034 →
      (L % 9 ≠ 3 ∧ L % 9 ≠ 5) →
      (∀ i : Fin 8, smallLengthPrimes i - 1 ∣ n →
        (L - L / smallLengthPrimes i) % smallLengthPrimes i ≤ 2) →
      n = 54 ∧ L = 82 := by
  decide +kernel

private theorem no_exponent_fifty_four_length_eighty_two :
    ∀ x : Fin 9, (∑ i ∈ Ico (x.val + 1) (x.val + 83), i ^ 54) ≠ (x.val + 83) ^ 54 := by
  decide +kernel

/-- All valuations below 1,056,771 require odd part at least twenty-nine. -/
theorem witness_odd_part_twenty_nine_or_large_valuation {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    29 ≤ ordCompl[2] n ∨ 1056771 ≤ padicValNat 2 n := by
  by_cases hvupper : 1056771 ≤ padicValNat 2 n
  · exact Or.inr hvupper
  left
  by_cases hv16 : 16 ≤ padicValNat 2 n
  · exact witness_odd_part_at_least_twenty_nine hn hN hk hs hv16 (by omega)
  by_contra! hsmall
  obtain ⟨he, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  have hd21 : 21 ≤ ordCompl[2] n :=
    (witness_odd_part_twenty_one_or_large_valuation hn hN hk hs).resolve_right (by omega)
  let d := ordCompl[2] n
  let v := padicValNat 2 n
  change n = d * 2 ^ v at heq
  have hoffset : d = 21 + 2 * ((d - 21) / 2) := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    change 21 ≤ d at hd21
    omega
  have hdfin : (d - 21) / 2 < 4 := by
    change d < 29 at hsmall
    omega
  have hvfin : v < 16 := by
    change ¬16 ≤ v at hv16
    omega
  have hp : 2 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v from hv)
  have hnupper : n ≤ 27 * 2 ^ v := by
    rw [heq]
    change Odd d at hodd
    change d < 29 at hsmall
    have := Nat.odd_iff.mp hodd
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj5 : j ≤ 5 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hu := (witness_endpoint_window hn hN hk hs).2
  have hcap : 6931 * ((N - k) + 1) < 10000 * n + 97034 := by omega
  have h9 := suffix_length_not_three_or_five (by omega) he (by omega) (by omega) hs
  have htests (i : Fin 8) (hi : smallLengthPrimes i - 1 ∣ n) :
      ((N - k) - (N - k) / smallLengthPrimes i) % smallLengthPrimes i ≤ 2 :=
    prime_suffix_count_mod_le_two (small_length_prime i) (by omega) hi (by omega) (by omega) hs
  have hn' : n = (21 + 2 * ((d - 21) / 2)) * 2 ^ v :=
    heq.trans (congrArg (· * 2 ^ v) hoffset)
  rw [hlen] at hcap h9
  have htn : 6931 * (8 * 2 ^ v * j + 3 - k % 2 + 1) <
      10000 * ((21 + 2 * ((d - 21) / 2)) * 2 ^ v) + 97034 := by
    rw [← hn']
    exact hcap
  have hc := small_odd_part_length_table ⟨(d - 21) / 2, hdfin⟩ ⟨v, hvfin⟩
    ⟨j, by omega⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv hj htn h9 (by
      intro i hi
      change smallLengthPrimes i - 1 ∣ (21 + 2 * ((d - 21) / 2)) * 2 ^ v at hi
      rw [← hn'] at hi
      simpa only [hlen] using htests i hi)
  obtain ⟨hn54, hL⟩ := hc
  change (21 + 2 * ((d - 21) / 2)) * 2 ^ v = 54 at hn54
  change 8 * 2 ^ v * j + 3 - k % 2 = 82 at hL
  rw [← hn'] at hn54
  rw [hn54] at hu hs
  exact no_exponent_fifty_four_length_eighty_two ⟨N - 83, by omega⟩ (by
    change (∑ i ∈ Ico (N - 83 + 1) (N - 83 + 83), i ^ 54) = (N - 83 + 83) ^ 54
    simpa only [show N - 83 + 1 = k by omega, show N - 83 + 83 = N by omega] using hs)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 5000 in
private theorem seven_block_early_residues_empty :
    blockEarlyResidues 7 599163 = ∅ := by decide +kernel

private theorem eight_block_valuation_lower {n v j N k : ℕ} (hn : 0 < n) (hdiv : 65536 ∣ n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v * j + 3 - k % 2)
    (hj : 0 < j) (hj8 : j ≤ 8) : 599163 ≤ v := by
  by_cases hj2 : j ≤ 2
  · have := two_dyadic_block_valuation_lower hn hdiv hN hk hs hlen hj hj2
    omega
  rcases (show j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
    h3 | h4 | h5 | h6 | h7 | h8
  · have hlength : N - k = 8 * 3 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h3, show 8 * 2 ^ v * 3 = 8 * 3 * 2 ^ v by ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength three_block_early_residues_empty
    omega
  · rw [h4, show 8 * 2 ^ v * 4 = 8 * 2 ^ (v + 2) by rw [pow_add]; ring] at hlen
    have := one_block_valuation_lower hn hdiv hN hk hs hlen
    omega
  · have hlength : N - k = 8 * 5 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h5, show 8 * 2 ^ v * 5 = 8 * 5 * 2 ^ v by ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength five_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 3 * 2 ^ (v + 1) + 3 - k % 2 := by
      rw [hlen, h6, show 8 * 2 ^ v * 6 = 8 * 3 * 2 ^ (v + 1) by rw [pow_succ]; ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength three_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 7 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h7, show 8 * 2 ^ v * 7 = 8 * 7 * 2 ^ v by ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength seven_block_early_residues_empty
    omega
  · rw [h8, show 8 * 2 ^ v * 8 = 8 * 2 ^ (v + 3) by rw [pow_add]; ring] at hlen
    have := one_block_valuation_lower hn hdiv hN hk hs hlen
    omega

/-- In this valuation range, a witness must have odd part at least fifty-one. -/
theorem witness_odd_part_at_least_fifty_one {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hv16 : 16 ≤ padicValNat 2 n) (hvupper : padicValNat 2 n < 599163) :
    51 ≤ ordCompl[2] n := by
  obtain ⟨_, _, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  let v := padicValNat 2 n
  let d := ordCompl[2] n
  change n = d * 2 ^ v at heq
  change 16 ≤ v at hv16
  change v < 599163 at hvupper
  change 51 ≤ d
  by_contra! hsmall
  have hd49 : d ≤ 49 := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    omega
  have hnupper : n ≤ 49 * 2 ^ v := by
    rw [heq]
    exact Nat.mul_le_mul_right _ hd49
  have hdiv : 65536 ∣ n := by
    rw [heq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) d
  have hp : 16 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ v by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj8 : j ≤ 8 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  have := eight_block_valuation_lower (by omega) hdiv hN hk hs hlen hj hj8
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 5000 in
private theorem nine_block_early_residues_empty :
    blockEarlyResidues 9 599163 = ∅ := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 5000 in
private theorem eleven_block_early_residues_empty :
    blockEarlyResidues 11 599163 = ∅ := by decide +kernel

private theorem twelve_block_valuation_lower {n v j N k : ℕ} (hn : 0 < n) (hdiv : 65536 ∣ n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hlen : N - k = 8 * 2 ^ v * j + 3 - k % 2)
    (hj : 0 < j) (hj12 : j ≤ 12) : 599163 ≤ v := by
  by_cases hj8 : j ≤ 8
  · have := eight_block_valuation_lower hn hdiv hN hk hs hlen hj hj8
    omega
  rcases (show j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 by omega) with h9 | h10 | h11 | h12
  · have hlength : N - k = 8 * 9 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h9, show 8 * 2 ^ v * 9 = 8 * 9 * 2 ^ v by ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength nine_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 5 * 2 ^ (v + 1) + 3 - k % 2 := by
      rw [hlen, h10, show 8 * 2 ^ v * 10 = 8 * 5 * 2 ^ (v + 1) by rw [pow_succ]; ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength five_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 11 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h11, show 8 * 2 ^ v * 11 = 8 * 11 * 2 ^ v by ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength eleven_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 3 * 2 ^ (v + 2) + 3 - k % 2 := by
      rw [hlen, h12, show 8 * 2 ^ v * 12 = 8 * 3 * 2 ^ (v + 2) by rw [pow_add]; ring]
    have := block_valuation_lower hn hdiv hN hk hs hlength three_block_early_residues_empty
    omega


/-- In this valuation range, a witness must have odd part at least seventy-three. -/
theorem witness_odd_part_at_least_seventy_three {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hv16 : 16 ≤ padicValNat 2 n) (hvupper : padicValNat 2 n < 599163) :
    73 ≤ ordCompl[2] n := by
  obtain ⟨_, _, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  let v := padicValNat 2 n
  let d := ordCompl[2] n
  change n = d * 2 ^ v at heq
  change 16 ≤ v at hv16
  change v < 599163 at hvupper
  change 73 ≤ d
  by_contra! hsmall
  have hd71 : d ≤ 71 := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    omega
  have hnupper : n ≤ 71 * 2 ^ v := by
    rw [heq]
    exact Nat.mul_le_mul_right _ hd71
  have hdiv : 65536 ∣ n := by
    rw [heq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) d
  have hp : 16 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ v by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj12 : j ≤ 12 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  have := twelve_block_valuation_lower (by omega) hdiv hN hk hs hlen hj hj12
  omega

private def mediumLengthPrimes : Fin 5 → ℕ := ![5, 17, 59, 67, 257]

set_option maxRecDepth 10000 in
private theorem medium_length_prime (i : Fin 5) : (mediumLengthPrimes i).Prime := by
  fin_cases i <;> norm_num [mediumLengthPrimes]

private def mediumLengthCases (n L : ℕ) : Prop :=
  (n = 62 ∧ L ∈ ({18, 19, 34, 35, 51, 67, 82, 83, 98, 99} : Finset ℕ)) ∨
    (n = 124 ∧ L ∈ ({99, 162, 163} : Finset ℕ)) ∨
    (n = 248 ∧ L ∈ ({195, 258} : Finset ℕ)) ∨ (n = 992 ∧ L = 1282)

private instance (n L : ℕ) : Decidable (mediumLengthCases n L) := by
  unfold mediumLengthCases
  infer_instance

private def mediumLengthTests (n L : ℕ) : Prop :=
  ∀ i : Fin 5, mediumLengthPrimes i - 1 ∣ n →
    (L - L / mediumLengthPrimes i) % mediumLengthPrimes i ≤ 2

private instance (n L : ℕ) : Decidable (mediumLengthTests n L) := by
  unfold mediumLengthTests
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem medium_odd_part_length_table :
    ∀ (d : Fin 3) (v : Fin 16) (j : Fin 7) (b : Fin 2), 0 < v.val → 0 < j.val →
      let n := (29 + 2 * d.val) * 2 ^ v.val
      let L := 8 * 2 ^ v.val * j.val + 3 - b.val
      6931 * (L + 1) < 10000 * n + 97034 →
      (L % 9 ≠ 3 ∧ L % 9 ≠ 5) →
      mediumLengthTests n L →
      mediumLengthCases n L := by
  decide +kernel

/-- At valuation below sixteen, a witness with odd part below thirty-five
must be one of three small exponents and have one of the listed lengths. -/
theorem witness_medium_odd_part_small_valuation_cases {n N k : ℕ}
    (hn : 3 < n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hsmall : ordCompl[2] n < 35) (hvupper : padicValNat 2 n < 16) :
    (n = 62 ∧ N - k ∈ ({18, 19, 34, 35, 51, 67, 82, 83, 98, 99} : Finset ℕ)) ∨
      (n = 124 ∧ N - k ∈ ({99, 162, 163} : Finset ℕ)) ∨
      (n = 248 ∧ N - k ∈ ({195, 258} : Finset ℕ)) := by
  obtain ⟨he, hv, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  have hd29 : 29 ≤ ordCompl[2] n :=
    (witness_odd_part_twenty_nine_or_large_valuation hn hN hk hs).resolve_right (by omega)
  let d := ordCompl[2] n
  let v := padicValNat 2 n
  change n = d * 2 ^ v at heq
  have hoffset : d = 29 + 2 * ((d - 29) / 2) := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    change 29 ≤ d at hd29
    omega
  have hdfin : (d - 29) / 2 < 3 := by
    change d < 35 at hsmall
    omega
  have hp : 2 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v from hv)
  have hnupper : n ≤ 33 * 2 ^ v := by
    rw [heq]
    change Odd d at hodd
    change d < 35 at hsmall
    have := Nat.odd_iff.mp hodd
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj6 : j ≤ 6 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hu := (witness_endpoint_window hn hN hk hs).2
  have hcap : 6931 * ((N - k) + 1) < 10000 * n + 97034 := by omega
  have h9 := suffix_length_not_three_or_five (by omega) he (by omega) (by omega) hs
  have htests (i : Fin 5) (hi : mediumLengthPrimes i - 1 ∣ n) :
      ((N - k) - (N - k) / mediumLengthPrimes i) % mediumLengthPrimes i ≤ 2 :=
    prime_suffix_count_mod_le_two (medium_length_prime i) (by omega) hi (by omega) (by omega) hs
  have hn' : n = (29 + 2 * ((d - 29) / 2)) * 2 ^ v :=
    heq.trans (congrArg (· * 2 ^ v) hoffset)
  have hc := medium_odd_part_length_table ⟨(d - 29) / 2, hdfin⟩ ⟨v, hvupper⟩
    ⟨j, by omega⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩ hv hj
    (by simpa only [hn', hlen] using hcap) (by simpa only [hlen] using h9)
    (by
      intro i hi
      change mediumLengthPrimes i - 1 ∣ (29 + 2 * ((d - 29) / 2)) * 2 ^ v at hi
      rw [← hn'] at hi
      simpa only [hlen] using htests i hi)
  change mediumLengthCases ((29 + 2 * ((d - 29) / 2)) * 2 ^ v)
    (8 * 2 ^ v * j + 3 - k % 2) at hc
  rw [← hn', ← hlen] at hc
  unfold mediumLengthCases at hc
  rcases hc with h | h | h | ⟨h992, h1282⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  exfalso
  have htest (p : ℕ) (hprime : p.Prime) (hp : 3 ≤ p) (hdp : p - 1 ∣ 992) :
      (1282 - 1282 / p) % p = if N % p = 0 then 0 else if N % p ≤ 1282 % p then 2 else 1 := by
    rw [← h1282]
    exact prime_suffix_count_endpoint_mod hprime hp (by omega) (h992.symm ▸ hdp)
      (by omega) (by omega) hs
  have h3 := htest 3 (by decide) (by decide) (by decide)
  have h5 := htest 5 (by decide) (by decide) (by decide)
  have h17 := htest 17 (by decide) (by decide) (by decide)
  have hoddN := Nat.odd_iff.mp (OMA.R_OeisA230718_conjecture_R1_H1_R1.odd_endpoint_of_eq hn hN hk hs)
  rw [h992] at hu
  have h3zero : N % 3 = 0 := by
    by_contra hz
    rw [if_neg hz] at h3
    split at h3 <;> norm_num at h3
  have h17zero : N % 17 = 0 := by
    by_contra hz
    rw [if_neg hz] at h17
    split at h17 <;> norm_num at h17
  have h51 : 51 ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 3 17) (Nat.dvd_of_mod_eq_zero h3zero) (Nat.dvd_of_mod_eq_zero h17zero)
  have h51zero := Nat.mod_eq_zero_of_dvd h51
  have hN_eq : N = 1377 := by omega
  norm_num [hN_eq] at h5

private def countMatchesEndpoint (p N L : ℕ) : Prop :=
  (L - L / p) % p = if N % p = 0 then 0 else if N % p ≤ L % p then 2 else 1

private instance (p N L : ℕ) : Decidable (countMatchesEndpoint p N L) := by
  unfold countMatchesEndpoint
  infer_instance

private theorem no_medium_window_62 :
    ∀ (N : Fin 104) (x : Fin 10), let L := (![18, 19, 34, 35, 51, 67, 82, 83, 98, 99] : Fin 10 → ℕ) x
      N.val % 2 = 1 → L < N.val → countMatchesEndpoint 3 N.val L →
      (∑ i ∈ Ico (N.val - L) N.val, i ^ 62) ≠ N.val ^ 62 := by decide +kernel

private theorem no_medium_window_124 :
    ∀ (N : Fin 193) (x : Fin 3), let L := (![99, 162, 163] : Fin 3 → ℕ) x
      N.val % 2 = 1 → L < N.val → countMatchesEndpoint 3 N.val L → countMatchesEndpoint 5 N.val L →
      (∑ i ∈ Ico (N.val - L) N.val, i ^ 124) ≠ N.val ^ 124 := by decide +kernel

private theorem no_medium_window_248 :
    ∀ (N : Fin 372) (x : Fin 2), let L := (![195, 258] : Fin 2 → ℕ) x
      N.val % 2 = 1 → L < N.val → countMatchesEndpoint 3 N.val L → countMatchesEndpoint 5 N.val L →
      (∑ i ∈ Ico (N.val - L) N.val, i ^ 248) ≠ N.val ^ 248 := by decide +kernel

/-- At every valuation below 1,056,771, a witness must have odd part at least
thirty-five. -/
theorem witness_odd_part_thirty_five_or_large_valuation {n N k : ℕ}
    (hn : 3 < n) (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    35 ≤ ordCompl[2] n ∨ 1056771 ≤ padicValNat 2 n := by
  by_cases hvupper : 1056771 ≤ padicValNat 2 n
  · exact Or.inr hvupper
  left
  by_cases hv16 : 16 ≤ padicValNat 2 n
  · exact witness_odd_part_at_least_thirty_five hn hN hk hs hv16 (by omega)
  by_contra! hsmall
  have hc := witness_medium_odd_part_small_valuation_cases hn hN hk hs hsmall (by omega)
  have he := OMA.R_OeisA230718_conjecture_R1_H1_R1_H2_R1.exponent_even hn hN hk hs
  have ho := Nat.odd_iff.mp (OMA.R_OeisA230718_conjecture_R1_H1_R1.odd_endpoint_of_eq hn hN hk hs)
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hu := (witness_endpoint_window hn hN hk hs).2
  have hL : N - k < N := by omega
  have hstart : N - (N - k) = k := by omega
  have hp3 : countMatchesEndpoint 3 N (N - k) :=
    prime_suffix_count_endpoint_mod (by decide : Nat.Prime 3) (by decide) (by omega)
      he.two_dvd (by omega) (by omega) hs
  have hp5 (hd : 4 ∣ n) : countMatchesEndpoint 5 N (N - k) :=
    prime_suffix_count_endpoint_mod (by decide : Nat.Prime 5) (by decide) (by omega)
      hd (by omega) (by omega) hs
  rcases hc with ⟨h62, hlen⟩ | ⟨h124, hlen⟩ | ⟨h248, hlen⟩
  · rw [h62] at hu hs
    have find : ∀ L ∈ ({18, 19, 34, 35, 51, 67, 82, 83, 98, 99} : Finset ℕ),
        ∃ x : Fin 10, (![18, 19, 34, 35, 51, 67, 82, 83, 98, 99] : Fin 10 → ℕ) x = L := by
      intro L h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨x, hx⟩ := find _ hlen
    exact no_medium_window_62 ⟨N, by omega⟩ x ho (hx.symm ▸ hL) (hx.symm ▸ hp3)
      (by change (∑ i ∈ Ico (N - _) N, i ^ 62) = N ^ 62
          rwa [hx, hstart])
  · have h5 := hp5 (h124.symm ▸ (by decide : 4 ∣ 124))
    rw [h124] at hu hs
    have find : ∀ L ∈ ({99, 162, 163} : Finset ℕ),
        ∃ x : Fin 3, (![99, 162, 163] : Fin 3 → ℕ) x = L := by
      intro L h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> decide
    obtain ⟨x, hx⟩ := find _ hlen
    exact no_medium_window_124 ⟨N, by omega⟩ x ho (hx.symm ▸ hL) (hx.symm ▸ hp3) (hx.symm ▸ h5)
      (by change (∑ i ∈ Ico (N - _) N, i ^ 124) = N ^ 124
          rwa [hx, hstart])
  · have h5 := hp5 (h248.symm ▸ (by decide : 4 ∣ 248))
    rw [h248] at hu hs
    have find : ∀ L ∈ ({195, 258} : Finset ℕ),
        ∃ x : Fin 2, (![195, 258] : Fin 2 → ℕ) x = L := by
      intro L h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> decide
    obtain ⟨x, hx⟩ := find _ hlen
    exact no_medium_window_248 ⟨N, by omega⟩ x ho (hx.symm ▸ hL) (hx.symm ▸ hp3) (hx.symm ▸ h5)
      (by change (∑ i ∈ Ico (N - _) N, i ^ 248) = N ^ 248
          rwa [hx, hstart])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 5000 in
private theorem thirteen_block_early_residue :
    blockEarlyResidues 13 599162 = {((2837, 2), 1)} := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 5000 in
private theorem fifteen_block_early_residues_empty :
    blockEarlyResidues 15 599162 = ∅ := by decide +kernel

private def thirteenBlockPrimes : Fin 8 → ℕ := ![4673, 7, 23, 80897, 7, 167, 11, 7]
private def thirteenBlockPowers : Fin 8 → ℕ := ![21590077, 44, 32, 4985615314, 44, 3462, 32, 44]

private theorem thirteen_block_prime (i : Fin 8) : (thirteenBlockPrimes i).Prime := by
  fin_cases i <;> norm_num [thirteenBlockPrimes]

set_option exponentiation.threshold 100000 in
private theorem thirteen_block_power (i : Fin 8) :
    2 ^ 80965 ≡ thirteenBlockPowers i [MOD thirteenBlockPrimes i * thirteenBlockPrimes i] := by
  apply (show ∀ a : Fin 8, 2 ^ 80965 ≡ thirteenBlockPowers a
    [MOD thirteenBlockPrimes a * thirteenBlockPrimes a] by decide +kernel)

private theorem thirteen_block_residue_contradiction {d n N k : ℕ} (hn : 0 < n)
    (hN : 3 ≤ N) (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hd : Odd d) (hd73 : 73 ≤ d) (hd87 : d ≤ 87) (hn' : n = d * 2 ^ 80965)
    (hlen : N - k = 8 * 13 * 2 ^ 80965 + 3 - k % 2) : False := by
  have hoffset : d = 73 + 2 * ((d - 73) / 2) := by
    have := Nat.odd_iff.mp hd
    omega
  let i : Fin 8 := ⟨(d - 73) / 2, by omega⟩
  let p := thirteenBlockPrimes i
  have hdiv_table : ∀ a : Fin 8, thirteenBlockPrimes a - 1 ∣ (73 + 2 * a.val) * 65536 := by decide
  have hdiv : p - 1 ∣ n := by
    have h := hdiv_table i
    change p - 1 ∣ (73 + 2 * ((d - 73) / 2)) * 65536 at h
    rw [← hoffset] at h
    rw [hn']
    exact h.trans (Nat.mul_dvd_mul_left d (pow_dvd_pow 2 (by decide : 16 ≤ 80965)))
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hp := thirteen_block_prime i
  have hcount := prime_suffix_count_mod_le_two hp hn hdiv (by omega) (by omega) hs
  rw [prefix_count_mod_square hp.pos] at hcount
  have hpow := ((thirteen_block_power i).mul_left (8 * 13)).add_right (3 - k % 2)
  change (8 * 13 * 2 ^ 80965 + (3 - k % 2)) % (p * p) =
    (8 * 13 * thirteenBlockPowers i + (3 - k % 2)) % (p * p) at hpow
  have hlength : N - k = 8 * 13 * 2 ^ 80965 + (3 - k % 2) := by omega
  rw [hlength, hpow] at hcount
  have hcheck : ∀ (a : Fin 8) (b : Fin 2),
      let q := thirteenBlockPrimes a
      let r := (8 * 13 * thirteenBlockPowers a + (3 - b.val)) % (q * q)
      2 < (r - r / q) % q := by decide
  exact (not_lt_of_ge hcount) (hcheck i ⟨k % 2, Nat.mod_lt _ (by decide)⟩)

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 5000 in
/-- The extra primes at the only thirteen-block residue strengthen the
odd-part lower bound throughout this valuation band. -/
theorem witness_odd_part_at_least_eighty_nine {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hv16 : 16 ≤ padicValNat 2 n) (hvupper : padicValNat 2 n < 599162) :
    89 ≤ ordCompl[2] n := by
  obtain ⟨_, _, hodd, heq⟩ := witness_exponent_decomposition hn hN hk hs
  let v := padicValNat 2 n
  let d := ordCompl[2] n
  change n = d * 2 ^ v at heq
  change 16 ≤ v at hv16
  change v < 599162 at hvupper
  change 89 ≤ d
  by_contra! hsmall
  have hd87 : d ≤ 87 := by
    change Odd d at hodd
    have := Nat.odd_iff.mp hodd
    omega
  have hnupper : n ≤ 87 * 2 ^ v := by
    rw [heq]
    exact Nat.mul_le_mul_right _ hd87
  have hdiv : 65536 ∣ n := by
    rw [heq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hv16) d
  have hp : 16 ≤ (2 : ℕ) ^ v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ v by omega)
  obtain ⟨j, hj, hlen⟩ := witness_length_blocks hn hN hk hs
  change N - k = 2 * 2 ^ (v + 2) * j + 3 - k % 2 at hlen
  rw [pow_add, show 2 * (2 ^ v * 2 ^ 2) = 8 * 2 ^ v by ring] at hlen
  have hj15 : j ≤ 15 := dyadic_block_count_le hn hN hk hs hlen (by omega)
  by_cases hj12 : j ≤ 12
  · have := twelve_block_valuation_lower (by omega) hdiv hN hk hs hlen hj hj12
    omega
  rcases (show j = 13 ∨ j = 14 ∨ j = 15 by omega) with h13 | h14 | h15
  · have hlength : N - k = 8 * 13 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h13, show 8 * 2 ^ v * 13 = 8 * 13 * 2 ^ v by ring]
    have hm := block_early_residue (by omega) hdiv hN hk hs hlength hvupper
    rw [thirteen_block_early_residue] at hm
    simp only [mem_singleton, Prod.mk.injEq] at hm
    have hv_eq : v = 80965 := by omega
    have hd73 : 73 ≤ d := by
      by_contra! hlt
      change Odd d at hodd
      have := Nat.odd_iff.mp hodd
      have hncap : n ≤ 71 * 2 ^ v := by
        rw [heq]
        exact Nat.mul_le_mul_right _ (by omega)
      have := dyadic_block_count_le (b := 12) hn hN hk hs hlen (by omega)
      omega
    rw [hv_eq] at heq hlength
    exact thirteen_block_residue_contradiction (by omega) hN hk hs hodd hd73 hd87 heq hlength
  · have hlength : N - k = 8 * 7 * 2 ^ (v + 1) + 3 - k % 2 := by
      rw [hlen, h14, show 8 * 2 ^ v * 14 = 8 * 7 * 2 ^ (v + 1) by rw [pow_succ]; ring]
    have := block_valuation_lower (by omega) hdiv hN hk hs hlength seven_block_early_residues_empty
    omega
  · have hlength : N - k = 8 * 15 * 2 ^ v + 3 - k % 2 := by
      rw [hlen, h15, show 8 * 2 ^ v * 15 = 8 * 15 * 2 ^ v by ring]
    exact (not_le_of_gt hvupper)
      (block_valuation_lower (by omega) hdiv hN hk hs hlength fifteen_block_early_residues_empty)

end A230718
