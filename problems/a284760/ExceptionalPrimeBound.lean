import Factor6263TwoMillion
import Squared6263

namespace OMA.A284760

open Finset

private theorem pow_length_le_prod_of_lower_bound (B : ℕ) (xs : List ℕ)
    (h : ∀ p ∈ xs, B ≤ p) : B ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- When all other prime divisors are at least B, the surviving prime
6263 contributes at most one smaller factor to a quartic zero. -/
theorem quartic_zero_factor_count_bound_with_6263 (n B : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 6263 → B ≤ p)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * B ^ (n.primeFactorsList.length - 1) ≤ n
    else B ^ n.primeFactorsList.length ≤ n := by
  have hn0 : n ≠ 0 := by omega
  by_cases hp : 6263 ∣ n
  · rw [if_pos hp]
    have hclass := quartic_zero_6263_class n hn ho hp hz
    have hsingle : ¬ 6263 ^ 2 ∣ n := fun h =>
      not_quartic_zero_of_6263_square_dvd_in_class n hn ho h hclass hz
    obtain ⟨t, rfl⟩ := hp
    have ht : t ≠ 0 := by
      intro h
      simp [h] at hn
    have hlen : (6263 * t).primeFactorsList.length = t.primeFactorsList.length + 1 := by
      have hh := (Nat.perm_primeFactorsList_mul (by decide : 6263 ≠ 0) ht).length_eq
      rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 6263), List.length_append] at hh
      simp only [List.length_singleton, Nat.add_comm 1] at hh
      exact hh
    have htprod := pow_length_le_prod_of_lower_bound B t.primeFactorsList fun q hq => by
      have hqt := Nat.dvd_of_mem_primeFactorsList hq
      apply hlarge q (Nat.prime_of_mem_primeFactorsList hq) (dvd_mul_of_dvd_right hqt 6263)
      rintro rfl
      exact hsingle (by rw [pow_two]; exact Nat.mul_dvd_mul_left 6263 hqt)
    rw [Nat.prod_primeFactorsList ht] at htprod
    rw [hlen, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left 6263 htprod
  · rw [if_neg hp]
    have hh := pow_length_le_prod_of_lower_bound B n.primeFactorsList fun q hq => by
      have hqn := Nat.dvd_of_mem_primeFactorsList hq
      exact hlarge q (Nat.prime_of_mem_primeFactorsList hq) hqn
        (fun he => hp (he ▸ hqn))
    simpa only [Nat.prod_primeFactorsList hn0] using hh

/-- The factor 6263 can survive its own cube test, but its cofactor
already has all prime factors at least B. Below 6263 * B² that cofactor
must therefore be prime. -/
theorem quartic_zero_6263_has_prime_cofactor_of_exceptional_bound (n B : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * B ^ 2)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 6263 → B ≤ p)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ B ≤ q ∧ q < B ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  have hclass := quartic_zero_6263_class n hn ho hp hz
  have hsingle : ¬ 6263 ^ 2 ∣ n := fun h =>
    not_quartic_zero_of_6263_square_dvd_in_class n hn ho h hclass hz
  obtain ⟨q, rfl⟩ := hp
  have hq : 1 < q := by
    by_contra! h
    obtain (rfl | rfl) : q = 0 ∨ q = 1 := by omega
    · simp at hn
    · exact hcomp (by norm_num)
  have hqlt : q < B ^ 2 := (Nat.mul_lt_mul_left (by decide : 0 < 6263)).mp hbound
  have hqno : ¬ 6263 ∣ q := fun h =>
    hsingle (by rw [pow_two]; exact Nat.mul_dvd_mul_left 6263 h)
  have hqfactors (p : ℕ) (hp : p.Prime) (hd : p ∣ q) : B ≤ p :=
    hlarge p hp (dvd_mul_of_dvd_right hd 6263) (fun he => hqno (he ▸ hd))
  have hqprime : q.Prime := by
    by_contra h
    have hm := Nat.minFac_prime (by omega : q ≠ 1)
    have hmin := hqfactors q.minFac hm (Nat.minFac_dvd q)
    exact (not_le_of_gt hqlt) ((Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (by omega : 0 < q) h))
  have hmul : 6263 * q ≡ q [MOD 6262] := by
    simpa only [one_mul] using (by decide : 6263 ≡ 1 [MOD 6262]).mul_right q
  exact ⟨q, hqprime, hqfactors q hqprime (dvd_refl q), hqlt, rfl, hmul.symm.trans hclass⟩

/-- A screen that leaves 6263 as its only exception still excludes
all composites below B² whenever the separate cofactor check covers that bound. -/
theorem not_quartic_zero_of_composite_lt_sq_with_6263 (n B : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < B ^ 2)
    (hcover : B ^ 2 ≤ 6263 * 2508089)
    (hexclude : ∀ p : ℕ, p.Prime → 5 ≤ p → p < B → p ∣ n → p ≠ 6263 →
      ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases hp : 6263 ∣ n
  · exact not_quartic_zero_of_composite_with_6263_lt_2508089_mul n hn ho hcomp hp (hbound.trans_le hcover)
  · apply not_quartic_zero_of_composite_lt_cutoff_sq n B hn ho hcomp hbound
    intro p hprime h5 hlt hpn
    exact hexclude p hprime h5 hlt hpn (fun he => hp (he ▸ hpn))

end OMA.A284760
