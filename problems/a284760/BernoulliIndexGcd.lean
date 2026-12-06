import PrimeBatch10400
import BernoulliTable
import BernoulliIndex28
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

private theorem prime_of_binary_lucas (p a : ℕ) (factors : List ℕ)
    (hprod : factors.prod = p - 1) (hprime : ∀ q ∈ factors, q.Prime)
    (hone : modularPower p a (p - 1) = 1)
    (hcheck : factors.all (fun q => modularPower p a ((p - 1) / q) % p != 1 % p) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← modularPower_cast, hone, Nat.cast_one]
  intro q hq hqd he
  have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun r hr => Nat.prime_iff.mp (hprime r hr)) (hprod ▸ hqd)
  have hc := List.all_eq_true.mp hcheck q hmem
  rw [← modularPower_cast] at he
  have hcast : (modularPower p a ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa only [Nat.cast_one] using he
  have heq := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
  change modularPower p a ((p - 1) / q) % p = 1 % p at heq
  simp [heq] at hc

set_option maxRecDepth 8192 in
private theorem prime_208153999 : Nat.Prime 208153999 := by
  apply prime_of_binary_lucas 208153999 7 [2, 3, 3, 13, 223, 3989] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_bernoulli_num_36 : Nat.Prime 26315271553053477373 := by
  apply prime_of_binary_lucas 26315271553053477373 29
    [2, 2, 3, 7, 17, 41, 59, 743, 8011, 1279877] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_bernoulli_num_42 : Nat.Prime 1520097643918070802691 := by
  apply prime_of_binary_lucas 1520097643918070802691 3
    [2, 3, 5, 7, 43, 6899, 117223, 208153999] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_208153999 | norm_num
  · decide +kernel
  · decide +kernel

private theorem not_quartic_zero_of_three_dvd_short_index_add_three (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : 3 ∣ p - 1)
    (hk : 3 ∣ ((n - 3) % (p - 1)) + 3)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : False := by
  have hg := Nat.dvd_gcd hk hp
  rw [shortBernoulliIndex_gcd n p (by omega)] at hg
  exact ((prime_obstructions_of_quartic_zero n (by omega) ho hz).1)
    (hg.trans (Nat.gcd_dvd_left _ _))

/-- The numerators at indices 36 and 42 each have a single prime
factor. In both cases its predecessor is divisible by three, which
would force the input to be divisible by three as well. -/
theorem quartic_zero_short_index_ne_36_and_42 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp5 : 5 ≤ p) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let k := (n - 3) % (p - 1)
    k ≠ 36 ∧ k ≠ 42 := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hb⟩ := quartic_zero_bernoulli_index n p hn ho hp5 hpn hz
  constructor
  · intro hk
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 36).num.natAbs = 26315271553053477373 by decide +kernel] at ha
    have hpval := (Nat.prime_dvd_prime_iff_eq hp prime_bernoulli_num_36).mp ha
    exact not_quartic_zero_of_three_dvd_short_index_add_three n p hn ho
      (by rw [hpval]; decide) (by rw [hk]; decide) hz
  · intro hk
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 42).num.natAbs = 1520097643918070802691 by decide +kernel] at ha
    have hpval := (Nat.prime_dvd_prime_iff_eq hp prime_bernoulli_num_42).mp ha
    exact not_quartic_zero_of_three_dvd_short_index_add_three n p hn ho
      (by rw [hpval]; decide) (by rw [hk]; decide) hz

set_option maxRecDepth 8192 in
private theorem prime_1001259881 : Nat.Prime 1001259881 := by
  apply prime_of_binary_lucas 1001259881 3 [2, 2, 2, 5, 17, 1472441] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_305065927 : Nat.Prime 305065927 := by
  apply prime_of_binary_lucas 305065927 3 [2, 3, 3, 3, 3, 11, 11, 79, 197] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_151628697551 : Nat.Prime 151628697551 := by
  apply prime_of_binary_lucas 151628697551 7 [2, 5, 5, 11, 17, 16216973] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

/-- The first three indices above the certified floor each have a
single possible prime after applying the exceptional-prime bound. -/
theorem quartic_zero_primes_at_indices_30_32_34 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp5 : 5 ≤ p) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let k := (n - 3) % (p - 1)
    (k = 30 → p = 1001259881) ∧ (k = 32 → p = 305065927) ∧
      (k = 34 → p = 151628697551) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hb⟩ := quartic_zero_bernoulli_index n p hn ho hp5 hpn hz
  have small (s : ℕ) (hs : 0 < s) (hbound : s < 10427) (h6263 : ¬ 6263 ∣ s)
      (hd : p ∣ s) : False := by
    have hlt := (Nat.le_of_dvd hs hd).trans_lt hbound
    exact h6263 ((eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp hlt hpn hz) ▸ hd)
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 30).num.natAbs = 8605 * 1001259881 by decide +kernel] at ha
    exact (hp.dvd_mul.mp ha).elim
      (fun h => (small 8605 (by decide) (by decide) (by decide) h).elim)
      (Nat.prime_dvd_prime_iff_eq hp prime_1001259881).mp
  · intro hk
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 32).num.natAbs = 37 * 683 * 305065927 by decide +kernel] at ha
    rcases hp.dvd_mul.mp ha with h | h
    · exact (hp.dvd_mul.mp h).elim
        (fun h => (small 37 (by decide) (by decide) (by decide) h).elim)
        (fun h => (small 683 (by decide) (by decide) (by decide) h).elim)
    · exact (Nat.prime_dvd_prime_iff_eq hp prime_305065927).mp h
  · intro hk
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 34).num.natAbs = 17 * 151628697551 by decide +kernel] at ha
    exact (hp.dvd_mul.mp ha).elim
      (fun h => (small 17 (by decide) (by decide) (by decide) h).elim)
      (Nat.prime_dvd_prime_iff_eq hp prime_151628697551).mp

set_option maxRecDepth 8192 in
private theorem prime_154210205991661 : Nat.Prime 154210205991661 := by
  apply prime_of_binary_lucas 154210205991661 10
    [2, 2, 3, 5, 7, 13, 19, 37, 367, 109471] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

theorem quartic_zero_prime_at_index_38 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp5 : 5 ≤ p) (hpn : p ∣ n)
    (hk : (n - 3) % (p - 1) = 38)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 154210205991661 := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, hhi, _, hb⟩ := quartic_zero_bernoulli_index n p hn ho hp5 hpn hz
  rw [hk, ← bernoulliTableValue_eq] at hb
  have ha := Int.natCast_dvd.mp hb
  rw [show (bernoulliTableValue 38).num.natAbs = 19 * 154210205991661 by decide +kernel] at ha
  rcases hp.dvd_mul.mp ha with h | h
  · have hsmall := Nat.le_of_dvd (by decide : 0 < 19) h
    change (n - 3) % (p - 1) ≤ p - 3 at hhi
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hp prime_154210205991661).mp h

/-- The remaining indices below 40 require a divisor too large
for an odd composite input below the stated bound. -/
theorem quartic_zero_short_index_ge_40_below_6263_mul_305065927 (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 6263 * 305065927)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    40 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, ht⟩ := hpn
  have htpos : 0 < t := by
    by_contra! h
    simp [show t = 0 by omega] at ht
    omega
  have htne : t ≠ 1 := by
    intro htone
    apply hcomp
    simpa [ht, htone] using hp
  have htd := Nat.minFac_dvd t
  have htprime := Nat.minFac_prime htne
  have htlo : 6263 ≤ t.minFac := by
    by_contra! h
    have hq : t.minFac ∣ n := ht ▸ dvd_mul_of_dvd_right htd p
    have he := eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n t.minFac hn ho htprime
      (by omega) hq hz
    omega
  have hlo : 6263 * p ≤ n := by
    rw [ht, mul_comm 6263 p]
    exact Nat.mul_le_mul_left p (htlo.trans (Nat.le_of_dvd htpos htd))
  have hidx := quartic_zero_bernoulli_index_ge_thirty n p hn ho hp5 ⟨t, ht⟩ hz
  obtain ⟨_, _, he, _⟩ := quartic_zero_bernoulli_index n p hn ho hp5 ⟨t, ht⟩ hz
  have hrows := quartic_zero_primes_at_indices_30_32_34 n p hn ho hp5 ⟨t, ht⟩ hz
  by_contra! h
  have hk : (n - 3) % (p - 1) = 30 ∨ (n - 3) % (p - 1) = 32 ∨
      (n - 3) % (p - 1) = 34 ∨ (n - 3) % (p - 1) = 36 ∨ (n - 3) % (p - 1) = 38 := by
    rw [Nat.even_iff] at he
    omega
  rcases hk with hk | hk | hk | hk | hk
  · have hq := hrows.1 hk
    omega
  · have hq := hrows.2.1 hk
    omega
  · have hq := hrows.2.2 hk
    omega
  · exact (quartic_zero_short_index_ne_36_and_42 n p hn ho hp5 ⟨t, ht⟩ hz).1 hk
  · have hq := quartic_zero_prime_at_index_38 n p hn ho hp5 ⟨t, ht⟩ hk hz
    omega

theorem quartic_zero_short_index_ge_34_below_6263_mul_305065927 (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 6263 * 305065927)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    34 ≤ (n - 3) % (p - 1) :=
  (by decide : 34 ≤ 40).trans
    (quartic_zero_short_index_ge_40_below_6263_mul_305065927 n p hn ho hcomp hp5 hpn hbound hz)

end OMA.A284760
