import EndpointBounds
import OMAReductions.R_OeisA230718_conjecture_R1_H1_R4
import OMAReductions.R_OeisA230718_conjecture_R1_H1_R1_H2_R1

/-! The endpoint window for the exact A230718 suffix equation. -/

open Finset

namespace A230718

private theorem even_witness_length {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2)) (he : Even n)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    2 * 2 ^ (padicValNat 2 n + 2) + 2 ≤ N - k := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have ho := OMA.R_OeisA230718_conjecture_R1_H1_R1.odd_endpoint_of_eq hn hN hk hs
  have hsub : ({N - 1, N - 2} : Finset ℕ) ⊆ Ico k N := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hpair := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i ^ n) hsub
    (fun i _ _ => Nat.zero_le _)
  rw [sum_insert (by simp only [mem_singleton]; omega), sum_singleton, hs] at hpair
  have hlen := OMA.R_OeisA230718_conjecture_R1_H1_R4.even_length_bound
    (by omega : 4 ≤ n) he hN hk hpair hs
  rw [Nat.odd_iff.mp ho] at hlen
  have hpow : 0 < (2 : ℕ) ^ (padicValNat 2 n + 2) := by positivity
  omega

/-- The window applies to every witness above exponent three. -/
theorem witness_endpoint_window {n N k : ℕ} (hn : 3 < n) (hN : 3 ≤ N)
    (hk : k ∈ Icc 1 (N - 2))
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (n : ℝ) < N * Real.log 2 ∧ 6931 * N < 10000 * n + 97034 := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have he := OMA.R_OeisA230718_conjecture_R1_H1_R1_H2_R1.exponent_even hn hN hk hs
  have hlen := even_witness_length hn hN hk he hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := one_le_padicValNat_of_dvd (by omega : n ≠ 0) he.two_dvd
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 ≤ padicValNat 2 n + 2 by omega)
  norm_num at hp
  exact ⟨endpoint_log_lower (by omega) (by omega) hs,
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

end A230718
