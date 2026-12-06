import BernoulliIndexCofactor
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

private theorem quartic_zero_cofactor_ge_6263 (n p t : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : p.Prime)
    (ht : n = p * t) (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    6263 ≤ t := by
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
  exact htlo.trans (Nat.le_of_dvd htpos htd)

/-- The remaining indices below 40 require a divisor too large
for an odd composite input below the stated bound. -/
theorem quartic_zero_short_index_ge_40_below_6263_mul_305065927 (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 6263 * 305065927)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    40 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, ht⟩ := hpn
  have htlo := quartic_zero_cofactor_ge_6263 n p t hn ho hcomp hp ht hz
  have hlo : 6263 * p ≤ n := by
    rw [ht, mul_comm 6263 p]
    exact Nat.mul_le_mul_left p htlo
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

/-- The residue forces the cofactor to reach at least p−1 when
the index plus three is smaller than every possible cofactor. -/
theorem quartic_zero_ge_prime_mul_pred_of_short_index_lt (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : p.Prime) (hpn : p ∣ n)
    (hk : ((n - 3) % (p - 1)) + 3 < min 6263 (p - 1))
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    p * (p - 1) ≤ n := by
  obtain ⟨t, ht⟩ := hpn
  have htlo := quartic_zero_cofactor_ge_6263 n p t hn ho hcomp hp ht hz
  have hk6263 := hk.trans_le (min_le_left _ _)
  have hkpred := hk.trans_le (min_le_right _ _)
  have hpone : p ≡ 1 [MOD p - 1] := by
    simpa only [Nat.sub_add_cancel hp.one_le, Nat.zero_add] using
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p - 1))).add_right 1)
  have hnt : n ≡ t [MOD p - 1] := by
    rw [ht]
    simpa only [one_mul] using hpone.mul_right t
  have hkn : ((n - 3) % (p - 1)) + 3 ≡ n [MOD p - 1] := by
    simpa only [Nat.sub_add_cancel (by omega : 3 ≤ n)] using
      (Nat.mod_modEq (n - 3) (p - 1)).add_right 3
  have htlarge : p - 1 ≤ t := by
    by_contra! h
    have hh := hkn.trans hnt
    change (((n - 3) % (p - 1)) + 3) % (p - 1) = t % (p - 1) at hh
    rw [Nat.mod_eq_of_lt hkpred, Nat.mod_eq_of_lt h] at hh
    omega
  rw [ht]
  exact Nat.mul_le_mul_left p htlarge

/-- The first four surviving indices also give a much larger bound
through the least positive cofactor in their residue class. -/
theorem quartic_zero_short_index_ge_40_below_305065927_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 305065927 * 305065926)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    40 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  have hidx := quartic_zero_bernoulli_index_ge_thirty n p hn ho hp5 hpn hz
  obtain ⟨_, _, he, _⟩ := quartic_zero_bernoulli_index n p hn ho hp5 hpn hz
  have hrows := quartic_zero_primes_at_indices_30_32_34 n p hn ho hp5 hpn hz
  by_contra! h
  have hk : (n - 3) % (p - 1) = 30 ∨ (n - 3) % (p - 1) = 32 ∨
      (n - 3) % (p - 1) = 34 ∨ (n - 3) % (p - 1) = 36 ∨ (n - 3) % (p - 1) = 38 := by
    rw [Nat.even_iff] at he
    omega
  have hlarge : 305065927 ≤ p := by
    rcases hk with hk | hk | hk | hk | hk
    · have hq := hrows.1 hk
      omega
    · have hq := hrows.2.1 hk
      omega
    · have hq := hrows.2.2 hk
      omega
    · exact ((quartic_zero_short_index_ne_36_and_42 n p hn ho hp5 hpn hz).1 hk).elim
    · have hq := quartic_zero_prime_at_index_38 n p hn ho hp5 hpn hk hz
      omega
  have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
    (lt_min (by omega) (by omega)) hz
  exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 305065926 ≤ p - 1)).trans hnmin)

set_option maxRecDepth 8192 in
private theorem prime_137616929 : Nat.Prime 137616929 := by
  apply prime_of_binary_lucas 137616929 3 [2, 2, 2, 2, 2, 67, 64187] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_19358878241 : Nat.Prime 19358878241 := by
  apply prime_of_binary_lucas 19358878241 3 [2, 2, 2, 2, 2, 5, 13, 9307153] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1897170067619 : Nat.Prime 1897170067619 := by
  apply prime_of_binary_lucas 1897170067619 2 [2, 7, 7, 19358878241] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime_19358878241 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2947939 : Nat.Prime 2947939 := by
  apply prime_of_binary_lucas 2947939 2 [2, 3, 7, 7, 37, 271] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1798482437 : Nat.Prime 1798482437 := by
  apply prime_of_binary_lucas 1798482437 2 [2, 2, 3371, 133379] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem quartic_zero_prime_ge_2947939_at_indices_40_44 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp5 : 5 ≤ p) (hpn : p ∣ n)
    (hk : (n - 3) % (p - 1) = 40 ∨ (n - 3) % (p - 1) = 44)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : 2947939 ≤ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hb⟩ := quartic_zero_bernoulli_index n p hn ho hp5 hpn hz
  have small (s : ℕ) (hs : 0 < s) (hbound : s < 10427) (h6263 : ¬ 6263 ∣ s)
      (hd : p ∣ s) : False := by
    have hlt := (Nat.le_of_dvd hs hd).trans_lt hbound
    exact h6263 ((eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp hlt hpn hz) ▸ hd)
  rcases hk with hk | hk
  · rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 40).num.natAbs = 137616929 * 1897170067619 by decide +kernel] at ha
    rcases hp.dvd_mul.mp ha with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp prime_137616929).mp h]
      decide
    · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1897170067619).mp h]
      decide
  · rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 44).num.natAbs = 649 * 8089 * (2947939 * 1798482437) by
      decide +kernel] at ha
    rcases hp.dvd_mul.mp ha with h | h
    · exact (hp.dvd_mul.mp h).elim
        (fun h => (small 649 (by decide) (by decide) (by decide) h).elim)
        (fun h => (small 8089 (by decide) (by decide) (by decide) h).elim)
    · rcases hp.dvd_mul.mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hp prime_2947939).mp h]
      · rw [(Nat.prime_dvd_prime_iff_eq hp prime_1798482437).mp h]
        decide

/-- The two remaining indices below 46 force p to be large enough
that its cofactor cannot fit below the stated input cutoff. -/
theorem quartic_zero_short_index_ge_46_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    46 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  have hidx := quartic_zero_short_index_ge_40_below_305065927_mul_pred n p hn ho hcomp hp5 hpn
    (by omega) hz
  obtain ⟨_, _, he, _⟩ := quartic_zero_bernoulli_index n p hn ho hp5 hpn hz
  have h42 := (quartic_zero_short_index_ne_36_and_42 n p hn ho hp5 hpn hz).2
  by_contra! h
  have hk : (n - 3) % (p - 1) = 40 ∨ (n - 3) % (p - 1) = 44 := by
    rw [Nat.even_iff] at he
    omega
  have hlarge := quartic_zero_prime_ge_2947939_at_indices_40_44 n p hn ho hp5 hpn hk hz
  have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
    (lt_min (by omega) (by omega)) hz
  exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 2947938 ≤ p - 1)).trans hnmin)

set_option maxRecDepth 8192 in
private theorem prime_383799511 : Nat.Prime 383799511 := by
  apply prime_of_binary_lucas 383799511 7 [2, 3, 3, 5, 43, 99173] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1880656837 : Nat.Prime 1880656837 := by
  apply prime_of_binary_lucas 1880656837 2 [2, 2, 3, 163, 659, 1459] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_67568238839737 : Nat.Prime 67568238839737 := by
  apply prime_of_binary_lucas 67568238839737 10 [2, 2, 2, 3, 3, 499, 1880656837] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_1880656837 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_153289748932447906241 : Nat.Prime 153289748932447906241 := by
  apply prime_of_binary_lucas 153289748932447906241 3 [2, 2, 2, 2, 2, 2, 5, 7, 7, 11, 569, 2077703, 751759] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

/-- Below the index-46 cutoff, index 48 has one local cube test
left after applying the numerator and cofactor restrictions. -/
theorem quartic_zero_short_index_ge_50_of_cube_exclusion (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (h48 : ¬ (56039 : ℤ) ^ 3 ∣ rangeMoment ℤ 56039 2857986)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    50 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  have hlo := quartic_zero_short_index_ge_46_below_2947939_mul_pred n p hn ho hcomp hp5 hpn hbound hz
  obtain ⟨hl, hh, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  by_contra! h
  have hk : (n - 3) % (p - 1) = 46 ∨ (n - 3) % (p - 1) = 48 := by
    rw [Nat.even_iff] at he
    omega
  have hpupper : p < 2947939 := by
    by_contra! hlarge
    have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
      (lt_min (by omega) (by omega)) hz
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 2947938 ≤ p - 1)).trans hnmin)
  have noSmall (s : ℕ) (hs : 0 < s) (hbound : s < 10427) (h6263 : ¬ 6263 ∣ s)
      (hd : p ∣ s) : False := by
    have hlt := (Nat.le_of_dvd hs hd).trans_lt hbound
    exact h6263 ((eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp hlt hpn hz) ▸ hd)
  rcases hk with hk | hk
  · rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 46).num.natAbs = 23 * (383799511 * 67568238839737) by
      decide +kernel] at ha
    rcases hp.dvd_mul.mp ha with h | h
    · exact noSmall 23 (by decide) (by decide) (by decide) h
    · rcases hp.dvd_mul.mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_383799511).mp h
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_67568238839737).mp h
        omega
  · have hc := (admissible_prime_cube_class_iff_bernoulli p _ hp5 hl (by omega)
        he ((prime_square_dvd_moment_iff_bernoulli_num p _ (by omega)
          (by omega)).mpr hb)).mpr hcombo
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 48).num.natAbs = 653 * (56039 * 153289748932447906241) by
      decide +kernel] at ha
    rcases hp.dvd_mul.mp ha with h | h
    · exact noSmall 653 (by decide) (by decide) (by decide) h
    · rcases hp.dvd_mul.mp h with h | h
      · have hpval := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 56039)).mp h
        rw [hk, hpval] at hc
        exact h48 hc
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_153289748932447906241).mp h
        omega

set_option maxRecDepth 8192 in
private theorem prime_417202699 : Nat.Prime 417202699 := by
  apply prime_of_binary_lucas 417202699 3 [2, 3, 11, 6321253] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_218636909 : Nat.Prime 218636909 := by
  apply prime_of_binary_lucas 218636909 2 [2, 2, 7, 7808461] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_437273819 : Nat.Prime 437273819 := by
  apply prime_of_binary_lucas 437273819 2 [2, 218636909] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl <;> first | exact prime_218636909 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_47464429777438199 : Nat.Prime 47464429777438199 := by
  apply prime_of_binary_lucas 47464429777438199 7 [2, 7, 7753303, 437273819] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_437273819 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_16709549 : Nat.Prime 16709549 := by
  apply prime_of_binary_lucas 16709549 2 [2, 2, 107, 39041] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_401029177 : Nat.Prime 401029177 := by
  apply prime_of_binary_lucas 401029177 5 [2, 2, 2, 3, 16709549] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime_16709549 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_25443007 : Nat.Prime 25443007 := by
  apply prime_of_binary_lucas 25443007 3 [2, 3, 4240501] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4534045619429 : Nat.Prime 4534045619429 := by
  apply prime_of_binary_lucas 4534045619429 10 [2, 2, 13, 23, 149, 25443007] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_25443007 | norm_num
  · decide +kernel
  · decide +kernel

/-- Once index 48 is excluded, the only local cube test below
index 54 at this input cutoff is at 58741. -/
theorem quartic_zero_short_index_ge_54_of_cube_exclusions (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (h48 : ¬ (56039 : ℤ) ^ 3 ∣ rangeMoment ℤ 56039 2857986)
    (h52 : ¬ (58741 : ℤ) ^ 3 ∣ rangeMoment ℤ 58741 3230752)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    54 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  have hlo := quartic_zero_short_index_ge_50_of_cube_exclusion n p hn ho hcomp hp5 hpn hbound h48 hz
  obtain ⟨hl, hh, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  by_contra! h
  have hk : (n - 3) % (p - 1) = 50 ∨ (n - 3) % (p - 1) = 52 := by
    rw [Nat.even_iff] at he
    omega
  have hpupper : p < 2947939 := by
    by_contra! hlarge
    have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
      (lt_min (by omega) (by omega)) hz
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 2947938 ≤ p - 1)).trans hnmin)
  have noSmall (s : ℕ) (hs : 0 < s) (hbound : s < 10427) (h6263 : ¬ 6263 ∣ s)
      (hd : p ∣ s) : False := by
    have hlt := (Nat.le_of_dvd hs hd).trans_lt hbound
    exact h6263 ((eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp hlt hpn hz) ▸ hd)
  rcases hk with hk | hk
  · rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 50).num.natAbs = 25 * (417202699 * 47464429777438199) by
      decide +kernel] at ha
    rcases hp.dvd_mul.mp ha with h | h
    · exact noSmall 25 (by decide) (by decide) (by decide) h
    · rcases hp.dvd_mul.mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_417202699).mp h
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_47464429777438199).mp h
        omega
  · have hc := (admissible_prime_cube_class_iff_bernoulli p _ hp5 hl (by omega)
        he ((prime_square_dvd_moment_iff_bernoulli_num p _ (by omega)
          (by omega)).mpr hb)).mpr hcombo
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 52).num.natAbs = 7501 * (58741 * (401029177 * 4534045619429)) by
      decide +kernel] at ha
    rcases hp.dvd_mul.mp ha with h | h
    · exact noSmall 7501 (by decide) (by decide) (by decide) h
    · rcases hp.dvd_mul.mp h with h | h
      · have hpval := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 58741)).mp h
        rw [hk, hpval] at hc
        exact h52 hc
      · rcases hp.dvd_mul.mp h with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hp prime_401029177).mp h
          omega
        · have := (Nat.prime_dvd_prime_iff_eq hp prime_4534045619429).mp h
          omega

set_option maxRecDepth 8192 in
private theorem prime_660183281 : Nat.Prime 660183281 := by
  apply prime_of_binary_lucas 660183281 3 [2, 2, 2, 2, 5, 139, 59369] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1140795281 : Nat.Prime 1140795281 := by
  apply prime_of_binary_lucas 1140795281 3 [2, 2, 2, 2, 5, 47, 127, 2389] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_11692061 : Nat.Prime 11692061 := by
  apply prime_of_binary_lucas 11692061 2 [2, 2, 5, 584603] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_70152367 : Nat.Prime 70152367 := by
  apply prime_of_binary_lucas 70152367 3 [2, 3, 11692061] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;> first | exact prime_11692061 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1120412849144121779 : Nat.Prime 1120412849144121779 := by
  apply prime_of_binary_lucas 1120412849144121779 2 [2, 7, 1140795281, 70152367] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact prime_1140795281 | exact prime_70152367 | norm_num
  · decide +kernel
  · decide +kernel

/-- The small numerator prime at index 54 violates the gcd
restriction. Both remaining numerator primes exceed the input cutoff
once its cofactor class is taken into account. -/
theorem quartic_zero_short_index_ne_54_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    (n - 3) % (p - 1) ≠ 54 := by
  intro hk
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hb⟩ := quartic_zero_bernoulli_index n p hn ho hp5 hpn hz
  rw [hk, ← bernoulliTableValue_eq] at hb
  have ha := Int.natCast_dvd.mp hb
  rw [show (bernoulliTableValue 54).num.natAbs = 39409 * (660183281 * 1120412849144121779) by
    decide +kernel] at ha
  rcases hp.dvd_mul.mp ha with h | h
  · have hpval := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 39409)).mp h
    exact not_quartic_zero_of_three_dvd_short_index_add_three n p hn ho
      (by rw [hpval]; decide) (by rw [hk]; decide) hz
  · have hlarge : 2947939 ≤ p := by
      rcases hp.dvd_mul.mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_660183281).mp h
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_1120412849144121779).mp h
        omega
    have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
      (lt_min (by omega) (by omega)) hz
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 2947938 ≤ p - 1)).trans hnmin)

set_option maxRecDepth 8192 in
private theorem prime_195623293 : Nat.Prime 195623293 := by
  apply prime_of_binary_lucas 195623293 2 [2, 2, 3, 37, 149, 2957] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_19088082706840550550313 : Nat.Prime 19088082706840550550313 := by
  apply prime_of_binary_lucas 19088082706840550550313 10
    [2, 2, 2, 3, 11, 1231, 11177, 26863, 195623293] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_195623293 | norm_num
  · decide +kernel
  · decide +kernel

/-- At index 56, only two numerator primes require cube tests below the cutoff. -/
theorem quartic_zero_short_index_ne_56_below_2947939_mul_pred (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (h113161 : ¬ (113161 : ℤ) ^ 3 ∣ rangeMoment ℤ 113161 6676496)
    (h163979 : ¬ (163979 : ℤ) ^ 3 ∣ rangeMoment ℤ 163979 9674758)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    (n - 3) % (p - 1) ≠ 56 := by
  intro hk
  have hp : p.Prime := Fact.out
  obtain ⟨hl, hh, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  have hc := (admissible_prime_cube_class_iff_bernoulli p _ hp5 hl (by omega)
      he ((prime_square_dvd_moment_iff_bernoulli_num p _ (by omega)
        (by omega)).mpr hb)).mpr hcombo
  rw [hk, ← bernoulliTableValue_eq] at hb
  have ha := Int.natCast_dvd.mp hb
  rw [show (bernoulliTableValue 56).num.natAbs =
    7 * (113161 * (163979 * 19088082706840550550313)) by decide +kernel] at ha
  rcases hp.dvd_mul.mp ha with h | h
  · have hpval := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).mp h
    have := eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp (by omega) hpn hz
    omega
  · rcases hp.dvd_mul.mp h with h | h
    · have hpval := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 113161)).mp h
      rw [hk, hpval] at hc
      exact h113161 hc
    · rcases hp.dvd_mul.mp h with h | h
      · have hpval := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 163979)).mp h
        rw [hk, hpval] at hc
        exact h163979 hc
      · have hpval := (Nat.prime_dvd_prime_iff_eq hp prime_19088082706840550550313).mp h
        have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
          (lt_min (by omega) (by omega)) hz
        have hlo : 2947939 ≤ p := by omega
        exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlo (by omega : 2947938 ≤ p - 1)).trans hnmin)

set_option maxRecDepth 8192 in
private theorem prime_6235242049 : Nat.Prime 6235242049 := by
  apply prime_of_binary_lucas 6235242049 19
    [2, 2, 2, 2, 2, 2, 3, 3, 7, 17, 17, 5351] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_275981 : Nat.Prime 275981 := by
  apply prime_of_binary_lucas 275981 2
    [2, 2, 5, 13799] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_37349583369104129 : Nat.Prime 37349583369104129 := by
  apply prime_of_binary_lucas 37349583369104129 3
    [2, 2, 2, 2, 2, 2, 2, 2, 53, 67, 275981, 148873] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_275981 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5549927 : Nat.Prime 5549927 := by
  apply prime_of_binary_lucas 5549927 5
    [2, 37, 37, 2027] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4374857 : Nat.Prime 4374857 := by
  apply prime_of_binary_lucas 4374857 3
    [2, 2, 2, 467, 1171] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2047433077 : Nat.Prime 2047433077 := by
  apply prime_of_binary_lucas 2047433077 2
    [2, 2, 3, 3, 13, 4374857] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact prime_4374857 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_632273 : Nat.Prime 632273 := by
  apply prime_of_binary_lucas 632273 3
    [2, 2, 2, 2, 43, 919] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1090002544153517 : Nat.Prime 1090002544153517 := by
  apply prime_of_binary_lucas 1090002544153517 2
    [2, 2, 7, 7, 47, 187141, 632273] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_632273 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_109317926249509865753025015237911 : Nat.Prime 109317926249509865753025015237911 := by
  apply prime_of_binary_lucas 109317926249509865753025015237911 11
    [2, 5, 11, 101, 4409, 2047433077, 1090002544153517] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_2047433077 | exact prime_1090002544153517 | norm_num
  · decide +kernel
  · decide +kernel

/-- Once index 56 is excluded, the only cube test below index 62
is the one at 186707 and index 58. -/
theorem quartic_zero_short_index_ge_62_of_cube_exclusion (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hlo : 58 ≤ (n - 3) % (p - 1))
    (h186707 : ¬ (186707 : ℤ) ^ 3 ∣ rangeMoment ℤ 186707 11389124)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    62 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hl, hh, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  by_contra! h
  have hk : (n - 3) % (p - 1) = 58 ∨ (n - 3) % (p - 1) = 60 := by
    rw [Nat.even_iff] at he
    omega
  have noLarge (hlarge : 2947939 ≤ p) : False := by
    have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
      (lt_min (by omega) (by omega)) hz
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 2947938 ≤ p - 1)).trans hnmin)
  have noSmall (s : ℕ) (hs : 0 < s) (hbound : s < 10427) (h6263 : ¬ 6263 ∣ s)
      (hd : p ∣ s) : False := by
    have hlt := (Nat.le_of_dvd hs hd).trans_lt hbound
    exact h6263 ((eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp hlt hpn hz) ▸ hd)
  rcases hk with hk | hk
  · have hc := (admissible_prime_cube_class_iff_bernoulli p _ hp5 hl (by omega)
        he ((prime_square_dvd_moment_iff_bernoulli_num p _ (by omega)
          (by omega)).mpr hb)).mpr hcombo
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 58).num.natAbs =
      (29 * 67) * (186707 * (6235242049 * 37349583369104129)) by decide +kernel] at ha
    rcases hp.dvd_mul.mp ha with h | h
    · exact noSmall _ (by decide) (by decide) (by decide) h
    · rcases hp.dvd_mul.mp h with h | h
      · have hpval := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 186707)).mp h
        rw [hk, hpval] at hc
        exact h186707 hc
      · apply noLarge
        rcases hp.dvd_mul.mp h with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hp prime_6235242049).mp h
          omega
        · have := (Nat.prime_dvd_prime_iff_eq hp prime_37349583369104129).mp h
          omega
  · rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 60).num.natAbs =
      2003 * (5549927 * 109317926249509865753025015237911) by decide +kernel] at ha
    rcases hp.dvd_mul.mp ha with h | h
    · exact noSmall _ (by decide) (by decide) (by decide) h
    · apply noLarge
      rcases hp.dvd_mul.mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_5549927).mp h
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_109317926249509865753025015237911).mp h
        omega

set_option maxRecDepth 8192 in
private theorem prime_266689 : Nat.Prime 266689 := by
  apply prime_of_binary_lucas 266689 7
    [2, 2, 2, 2, 2, 2, 3, 3, 463] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2495813 : Nat.Prime 2495813 := by
  apply prime_of_binary_lucas 2495813 2
    [2, 2, 11, 131, 433] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_329447317 : Nat.Prime 329447317 := by
  apply prime_of_binary_lucas 329447317 5
    [2, 2, 3, 11, 2495813] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact prime_2495813 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_10296431861 : Nat.Prime 10296431861 := by
  apply prime_of_binary_lucas 10296431861 10
    [2, 2, 5, 11, 13, 1327, 2713] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4592208610007 : Nat.Prime 4592208610007 := by
  apply prime_of_binary_lucas 4592208610007 5
    [2, 223, 10296431861] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;>
      first | exact prime_10296431861 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_8265975498012601 : Nat.Prime 8265975498012601 := by
  apply prime_of_binary_lucas 8265975498012601 14
    [2, 2, 2, 3, 3, 5, 5, 4592208610007] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact prime_4592208610007 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_28765594733083851481 : Nat.Prime 28765594733083851481 := by
  apply prime_of_binary_lucas 28765594733083851481 7
    [2, 2, 2, 3, 5, 29, 8265975498012601] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_8265975498012601 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_223423 : Nat.Prime 223423 := by
  apply prime_of_binary_lucas 223423 5
    [2, 3, 23, 1619] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1226592271 : Nat.Prime 1226592271 := by
  apply prime_of_binary_lucas 1226592271 7
    [2, 3, 3, 5, 61, 223423] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_223423 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_276587 : Nat.Prime 276587 := by
  apply prime_of_binary_lucas 276587 2
    [2, 41, 3373] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_179781551 : Nat.Prime 179781551 := by
  apply prime_of_binary_lucas 179781551 11
    [2, 5, 5, 13, 276587] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact prime_276587 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_9867871345074121 : Nat.Prime 9867871345074121 := by
  apply prime_of_binary_lucas 9867871345074121 26
    [2, 2, 2, 3, 3, 5, 7, 23, 947, 179781551] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_179781551 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2526175064338974977 : Nat.Prime 2526175064338974977 := by
  apply prime_of_binary_lucas 2526175064338974977 3
    [2, 2, 2, 2, 2, 2, 2, 2, 9867871345074121] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl <;>
      first | exact prime_9867871345074121 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_954894174320132541307 : Nat.Prime 954894174320132541307 := by
  apply prime_of_binary_lucas 954894174320132541307 3
    [2, 3, 3, 3, 7, 2526175064338974977] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact prime_2526175064338974977 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1745546550657202285509197 : Nat.Prime 1745546550657202285509197 := by
  apply prime_of_binary_lucas 1745546550657202285509197 2
    [2, 2, 457, 954894174320132541307] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;>
      first | exact prime_954894174320132541307 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_87057315354522179184989699791727 : Nat.Prime 87057315354522179184989699791727 := by
  apply prime_of_binary_lucas 87057315354522179184989699791727 5
    [2, 41, 353, 1723, 1745546550657202285509197] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_1745546550657202285509197 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_872089381 : Nat.Prime 872089381 := by
  apply prime_of_binary_lucas 872089381 2
    [2, 2, 3, 3, 5, 109, 44449] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_16222499 : Nat.Prime 16222499 := by
  apply prime_of_binary_lucas 16222499 2
    [2, 23, 73, 4831] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_32444999 : Nat.Prime 32444999 := by
  apply prime_of_binary_lucas 32444999 11
    [2, 16222499] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl <;>
      first | exact prime_16222499 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_13947910400107 : Nat.Prime 13947910400107 := by
  apply prime_of_binary_lucas 13947910400107 2
    [2, 3, 3, 3, 19, 419, 32444999] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_32444999 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_159562251828620181390358590156239282938769 : Nat.Prime 159562251828620181390358590156239282938769 := by
  apply prime_of_binary_lucas 159562251828620181390358590156239282938769 3
    [2, 2, 2, 2, 13, 151, 227, 1423, 12553, 103001, 872089381, 13947910400107] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_872089381 | exact prime_13947910400107 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1822329343 : Nat.Prime 1822329343 := by
  apply prime_of_binary_lucas 1822329343 3
    [2, 3, 3, 59, 797, 2153] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_3397729 : Nat.Prime 3397729 := by
  apply prime_of_binary_lucas 3397729 7
    [2, 2, 2, 2, 2, 3, 35393] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl <;>
      norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_186222731033 : Nat.Prime 186222731033 := by
  apply prime_of_binary_lucas 186222731033 3
    [2, 2, 2, 13, 17, 31, 3397729] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_3397729 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4456026908476556474377 : Nat.Prime 4456026908476556474377 := by
  apply prime_of_binary_lucas 4456026908476556474377 5
    [2, 2, 2, 3, 3, 7, 7, 19, 487, 733, 186222731033] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_186222731033 | norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5525473366510930028227481 : Nat.Prime 5525473366510930028227481 := by
  apply prime_of_binary_lucas 5525473366510930028227481 3
    [2, 2, 2, 5, 31, 4456026908476556474377] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact prime_4456026908476556474377 | norm_num
  · decide +kernel
  · decide +kernel

/-- Below the input cutoff, excluding indices 62 through 68 needs
only the local cube tests at 266689 and 123143. -/
theorem quartic_zero_short_index_ge_70_of_cube_exclusions (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hlo : 62 ≤ (n - 3) % (p - 1))
    (h266689 : ¬ (266689 : ℤ) ^ 3 ∣ rangeMoment ℤ 266689 17334782)
    (h123143 : ¬ (123143 : ℤ) ^ 3 ∣ rangeMoment ℤ 123143 8743150)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    70 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hl, hh, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  have hc := (admissible_prime_cube_class_iff_bernoulli p _ hp5 hl (by omega)
      he ((prime_square_dvd_moment_iff_bernoulli_num p _ (by omega)
        (by omega)).mpr hb)).mpr hcombo
  by_contra! h
  have hk : (n - 3) % (p - 1) = 62 ∨ (n - 3) % (p - 1) = 64 ∨
      (n - 3) % (p - 1) = 66 ∨ (n - 3) % (p - 1) = 68 := by
    rw [Nat.even_iff] at he
    omega
  have noLarge (hlarge : 2947939 ≤ p) : False := by
    have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
      (lt_min (by omega) (by omega)) hz
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 2947938 ≤ p - 1)).trans hnmin)
  have noSmall (hsmall : p < 10427) (hne : p ≠ 6263) : False :=
    hne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp hsmall hpn hz)
  have candidates (k : ℕ) (ps : List ℕ)
      (hprod : (bernoulliTableValue k).num.natAbs = ps.prod)
      (hprimes : ∀ q ∈ ps, q.Prime) (hk : (n - 3) % (p - 1) = k) : p ∈ ps := by
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [hprod] at ha
    exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
      (fun q hq => Nat.prime_iff.mp (hprimes q hq)) ha
  rcases hk with hk | hk | hk | hk
  · have hm := candidates 62 [31, 157, 266689, 329447317, 28765594733083851481] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
          first | exact prime_266689 | exact prime_329447317 | exact prime_28765594733083851481 | norm_num) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · rw [hk] at hc
      exact h266689 hc
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 64 [1226592271, 87057315354522179184989699791727] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl
        · exact prime_1226592271
        · exact prime_87057315354522179184989699791727) hk
    simp at hm
    rcases hm with rfl | rfl
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 66 [11, 839, 159562251828620181390358590156239282938769] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;>
          first | exact prime_159562251828620181390358590156239282938769 | norm_num) hk
    simp at hm
    rcases hm with rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 68 [17, 37, 101, 123143, 1822329343, 5525473366510930028227481] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact prime_1822329343 | exact prime_5525473366510930028227481 | norm_num) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · rw [hk] at hc
      exact h123143 hc
    · exact noLarge (by decide)
    · exact noLarge (by decide)

set_option maxRecDepth 8192 in
private theorem prime_688531 : Nat.Prime 688531 := by
  apply prime_of_binary_lucas 688531 2
    [2, 3, 5, 59, 389] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_154829413 : Nat.Prime 154829413 := by
  apply prime_of_binary_lucas 154829413 5
    [2, 2, 3, 3, 43, 100019] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1180419444713 : Nat.Prime 1180419444713 := by
  apply prime_of_binary_lucas 1180419444713 3
    [2, 2, 2, 953, 154829413] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_154829413
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_62378085136413773 : Nat.Prime 62378085136413773 := by
  apply prime_of_binary_lucas 62378085136413773 2
    [2, 2, 11, 1201, 1180419444713] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1180419444713
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_20210499584198062453 : Nat.Prime 20210499584198062453 := by
  apply prime_of_binary_lucas 20210499584198062453 2
    [2, 2, 3, 3, 3, 3, 62378085136413773] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_62378085136413773
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_46024360517 : Nat.Prime 46024360517 := by
  apply prime_of_binary_lucas 46024360517 2
    [2, 2, 19, 73, 1381, 6007] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_920487210341 : Nat.Prime 920487210341 := by
  apply prime_of_binary_lucas 920487210341 2
    [2, 2, 5, 46024360517] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_46024360517
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_3090850068576441179447 : Nat.Prime 3090850068576441179447 := by
  apply prime_of_binary_lucas 3090850068576441179447 5
    [2, 103, 193, 84457, 920487210341] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_920487210341
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_3112655297839 : Nat.Prime 3112655297839 := by
  apply prime_of_binary_lucas 3112655297839 3
    [2, 3, 223, 24103, 96517] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1518883 : Nat.Prime 1518883 := by
  apply prime_of_binary_lucas 1518883 2
    [2, 3, 17, 14891] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6075533 : Nat.Prime 6075533 := by
  apply prime_of_binary_lucas 6075533 2
    [2, 2, 1518883] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_1518883
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_968857 : Nat.Prime 968857 := by
  apply prime_of_binary_lucas 968857 5
    [2, 2, 2, 3, 7, 73, 79] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_10414174135297 : Nat.Prime 10414174135297 := by
  apply prime_of_binary_lucas 10414174135297 5
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3499, 968857] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_968857
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_67367938638598704391 : Nat.Prime 67367938638598704391 := by
  apply prime_of_binary_lucas 67367938638598704391 12
    [2, 3, 5, 383, 563, 10414174135297] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10414174135297
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1872341908760688976794226499636304357567811 : Nat.Prime 1872341908760688976794226499636304357567811 := by
  apply prime_of_binary_lucas 1872341908760688976794226499636304357567811 3
    [2, 3, 3, 5, 7, 59, 1031, 6947, 17183, 6075533, 67367938638598704391] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6075533
    · exact prime_67367938638598704391
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_680212009 : Nat.Prime 680212009 := by
  apply prime_of_binary_lucas 680212009 37
    [2, 2, 2, 3, 3, 7, 19, 251, 283] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2720848037 : Nat.Prime 2720848037 := by
  apply prime_of_binary_lucas 2720848037 2
    [2, 2, 680212009] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_680212009
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_802157353 : Nat.Prime 802157353 := by
  apply prime_of_binary_lucas 802157353 5
    [2, 2, 2, 3, 19, 101, 17417] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_113906344127 : Nat.Prime 113906344127 := by
  apply prime_of_binary_lucas 113906344127 5
    [2, 71, 802157353] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_802157353
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_671887 : Nat.Prime 671887 := by
  apply prime_of_binary_lucas 671887 5
    [2, 3, 3, 163, 229] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_10757686227599 : Nat.Prime 10757686227599 := by
  apply prime_of_binary_lucas 10757686227599 17
    [2, 277, 28901, 671887] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_671887
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_923038305114085622008920911661422572613197507651 : Nat.Prime 923038305114085622008920911661422572613197507651 := by
  apply prime_of_binary_lucas 923038305114085622008920911661422572613197507651 3
    [2, 3, 5, 5, 7, 11, 13, 19, 19, 31, 37, 61, 73, 2720848037, 113906344127, 10757686227599] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2720848037
    · exact prime_113906344127
    · exact prime_10757686227599
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1390627013917 : Nat.Prime 1390627013917 := by
  apply prime_of_binary_lucas 1390627013917 5
    [2, 2, 3, 7, 271, 2707, 22567] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_388823 : Nat.Prime 388823 := by
  apply prime_of_binary_lucas 388823 5
    [2, 7, 27773] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_625913 : Nat.Prime 625913 := by
  apply prime_of_binary_lucas 625913 3
    [2, 2, 2, 7, 11177] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_927603067 : Nat.Prime 927603067 := by
  apply prime_of_binary_lucas 927603067 2
    [2, 3, 13, 19, 625913] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_625913
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6307774027978028638163 : Nat.Prime 6307774027978028638163 := by
  apply prime_of_binary_lucas 6307774027978028638163 2
    [2, 13, 19, 29, 11171, 42491, 927603067] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_927603067
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_445128662328843892787292653426309 : Nat.Prime 445128662328843892787292653426309 := by
  apply prime_of_binary_lucas 445128662328843892787292653426309 2
    [2, 2, 17, 17, 157, 388823, 6307774027978028638163] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_388823
    · exact prime_6307774027978028638163
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_22284285930116236430122855560372707885169924709 : Nat.Prime 22284285930116236430122855560372707885169924709 := by
  apply prime_of_binary_lucas 22284285930116236430122855560372707885169924709 2
    [2, 2, 3, 3, 1390627013917, 445128662328843892787292653426309] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1390627013917
    · exact prime_445128662328843892787292653426309
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 600000 in
/-- Below the input cutoff, excluding indices 70 through 76 needs
only the local cube tests at 688531 and 58231. -/
theorem quartic_zero_short_index_ge_78_of_cube_exclusions (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hlo : 70 ≤ (n - 3) % (p - 1))
    (h688531 : ¬ (688531 : ℤ) ^ 3 ∣ rangeMoment ℤ 688531 50262760)
    (h58231 : ¬ (58231 : ℤ) ^ 3 ∣ rangeMoment ℤ 58231 4600246)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    78 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hl, hh, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  have hc := (admissible_prime_cube_class_iff_bernoulli p _ hp5 hl (by omega)
      he ((prime_square_dvd_moment_iff_bernoulli_num p _ (by omega)
        (by omega)).mpr hb)).mpr hcombo
  by_contra! h
  have hk : (n - 3) % (p - 1) = 70 ∨ (n - 3) % (p - 1) = 72 ∨
      (n - 3) % (p - 1) = 74 ∨ (n - 3) % (p - 1) = 76 := by
    rw [Nat.even_iff] at he
    omega
  have noLarge (hlarge : 2947939 ≤ p) : False := by
    have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
      (lt_min (by omega) (by omega)) hz
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 2947938 ≤ p - 1)).trans hnmin)
  have noSmall (hsmall : p < 10427) (hne : p ≠ 6263) : False :=
    hne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp hsmall hpn hz)
  have candidates (k : ℕ) (ps : List ℕ)
      (hprod : (bernoulliTableValue k).num.natAbs = ps.prod)
      (hprimes : ∀ q ∈ ps, q.Prime) (hk : (n - 3) % (p - 1) = k) : p ∈ ps := by
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [hprod] at ha
    exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
      (fun q hq => Nat.prime_iff.mp (hprimes q hq)) ha
  rcases hk with hk | hk | hk | hk
  · have hm := candidates 70 [5, 7, 688531, 20210499584198062453, 3090850068576441179447] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_688531
        · exact prime_20210499584198062453
        · exact prime_3090850068576441179447) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · rw [hk] at hc
      exact h688531 hc
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 72 [3112655297839, 1872341908760688976794226499636304357567811] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl
        · exact prime_3112655297839
        · exact prime_1872341908760688976794226499636304357567811) hk
    simp at hm
    rcases hm with rfl | rfl
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 74 [37, 923038305114085622008920911661422572613197507651] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl
        · norm_num
        · exact prime_923038305114085622008920911661422572613197507651) hk
    simp at hm
    rcases hm with rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 76 [19, 58231, 22284285930116236430122855560372707885169924709] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_22284285930116236430122855560372707885169924709) hk
    simp at hm
    rcases hm with rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · rw [hk] at hc
      exact h58231 hc
    · exact noLarge (by decide)

set_option maxRecDepth 8192 in
private theorem prime_453643 : Nat.Prime 453643 := by
  apply prime_of_binary_lucas 453643 3
    [2, 3, 7, 7, 1543] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1814573 : Nat.Prime 1814573 := by
  apply prime_of_binary_lucas 1814573 2
    [2, 2, 453643] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_453643
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_3683583191 : Nat.Prime 3683583191 := by
  apply prime_of_binary_lucas 3683583191 7
    [2, 5, 7, 29, 1814573] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1814573
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_787388008575397 : Nat.Prime 787388008575397 := by
  apply prime_of_binary_lucas 787388008575397 2
    [2, 2, 3, 47, 379, 3683583191] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3683583191
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_610157 : Nat.Prime 610157 := by
  apply prime_of_binary_lucas 610157 2
    [2, 2, 152539] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_392831 : Nat.Prime 392831 := by
  apply prime_of_binary_lucas 392831 17
    [2, 5, 163, 241] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_19641551 : Nat.Prime 19641551 := by
  apply prime_of_binary_lucas 19641551 13
    [2, 5, 5, 392831] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_392831
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_117849307 : Nat.Prime 117849307 := by
  apply prime_of_binary_lucas 117849307 2
    [2, 3, 19641551] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_19641551
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_33364652939596337 : Nat.Prime 33364652939596337 := by
  apply prime_of_binary_lucas 33364652939596337 3
    [2, 2, 2, 2, 29, 610157, 117849307] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_610157
    · exact prime_117849307
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_271553 : Nat.Prime 271553 := by
  apply prime_of_binary_lucas 271553 3
    [2, 2, 2, 2, 2, 2, 4243] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_19290038909 : Nat.Prime 19290038909 := by
  apply prime_of_binary_lucas 19290038909 2
    [2, 2, 7, 43, 59, 271553] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_271553
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_374458235301509 : Nat.Prime 374458235301509 := by
  apply prime_of_binary_lucas 374458235301509 2
    [2, 2, 23, 211, 19290038909] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_19290038909
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1214698595111676682009391 : Nat.Prime 1214698595111676682009391 := by
  apply prime_of_binary_lucas 1214698595111676682009391 11
    [2, 5, 17, 431, 44273, 374458235301509] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_374458235301509
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5009593 : Nat.Prime 5009593 := by
  apply prime_of_binary_lucas 5009593 11
    [2, 2, 2, 3, 7, 29819] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1688047 : Nat.Prime 1688047 := by
  apply prime_of_binary_lucas 1688047 3
    [2, 3, 353, 797] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_141795949 : Nat.Prime 141795949 := by
  apply prime_of_binary_lucas 141795949 2
    [2, 2, 3, 7, 1688047] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1688047
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_848803 : Nat.Prime 848803 := by
  apply prime_of_binary_lucas 848803 3
    [2, 3, 241, 587] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_974657 : Nat.Prime 974657 := by
  apply prime_of_binary_lucas 974657 3
    [2, 2, 2, 2, 2, 2, 97, 157] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_26599019 : Nat.Prime 26599019 := by
  apply prime_of_binary_lucas 26599019 2
    [2, 3221, 4129] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_34882562418949036291 : Nat.Prime 34882562418949036291 := by
  apply prime_of_binary_lucas 34882562418949036291 2
    [2, 3, 5, 1069, 2389, 17117, 26599019] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_26599019
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_969983603247099340617362338794263364709 : Nat.Prime 969983603247099340617362338794263364709 := by
  apply prime_of_binary_lucas 969983603247099340617362338794263364709 2
    [2, 2, 3, 3, 13, 71821, 848803, 974657, 34882562418949036291] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_848803
    · exact prime_974657
    · exact prime_34882562418949036291
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_433189931 : Nat.Prime 433189931 := by
  apply prime_of_binary_lucas 433189931 2
    [2, 5, 19, 263, 8669] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2067041 : Nat.Prime 2067041 := by
  apply prime_of_binary_lucas 2067041 3
    [2, 2, 2, 2, 2, 5, 12919] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_15271298909 : Nat.Prime 15271298909 := by
  apply prime_of_binary_lucas 15271298909 2
    [2, 2, 1847, 2067041] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2067041
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1615849 : Nat.Prime 1615849 := by
  apply prime_of_binary_lucas 1615849 19
    [2, 2, 2, 3, 13, 5179] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5323284517 : Nat.Prime 5323284517 := by
  apply prime_of_binary_lucas 5323284517 6
    [2, 2, 3, 11, 4877, 8269] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_127758828409 : Nat.Prime 127758828409 := by
  apply prime_of_binary_lucas 127758828409 19
    [2, 2, 2, 3, 5323284517] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5323284517
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1215497493483227 : Nat.Prime 1215497493483227 := by
  apply prime_of_binary_lucas 1215497493483227 2
    [2, 67, 71, 127758828409] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_127758828409
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_101699047996007277615356941 : Nat.Prime 101699047996007277615356941 := by
  apply prime_of_binary_lucas 101699047996007277615356941 2
    [2, 2, 3, 5, 863, 1615849, 1215497493483227] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1615849
    · exact prime_1215497493483227
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_267564809427749238542649199594159701256952090203379 : Nat.Prime 267564809427749238542649199594159701256952090203379 := by
  apply prime_of_binary_lucas 267564809427749238542649199594159701256952090203379 2
    [2, 198851, 433189931, 15271298909, 101699047996007277615356941] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_433189931
    · exact prime_15271298909
    · exact prime_101699047996007277615356941
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_14398399 : Nat.Prime 14398399 := by
  apply prime_of_binary_lucas 14398399 3
    [2, 3, 3, 3, 3, 7, 12697] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_3128253760337 : Nat.Prime 3128253760337 := by
  apply prime_of_binary_lucas 3128253760337 3
    [2, 2, 2, 2, 37, 367, 14398399] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_14398399
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1640237294157499211 : Nat.Prime 1640237294157499211 := by
  apply prime_of_binary_lucas 1640237294157499211 2
    [2, 5, 52433, 3128253760337] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3128253760337
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_167304204004064919523 : Nat.Prime 167304204004064919523 := by
  apply prime_of_binary_lucas 167304204004064919523 2
    [2, 3, 17, 1640237294157499211] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1640237294157499211
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1024520221 : Nat.Prime 1024520221 := by
  apply prime_of_binary_lucas 1024520221 10
    [2, 2, 3, 3, 5, 257, 22147] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6147121327 : Nat.Prime 6147121327 := by
  apply prime_of_binary_lucas 6147121327 3
    [2, 3, 1024520221] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1024520221
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_553240919431 : Nat.Prime 553240919431 := by
  apply prime_of_binary_lucas 553240919431 6
    [2, 3, 3, 5, 6147121327] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6147121327
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_10048441791823888109 : Nat.Prime 10048441791823888109 := by
  apply prime_of_binary_lucas 10048441791823888109 2
    [2, 2, 17, 47, 5683, 553240919431] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_553240919431
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1337565752070347772584285623 : Nat.Prime 1337565752070347772584285623 := by
  apply prime_of_binary_lucas 1337565752070347772584285623 3
    [2, 3, 13, 19, 89819, 10048441791823888109] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10048441791823888109
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_22075185172169019638731049921993 : Nat.Prime 22075185172169019638731049921993 := by
  apply prime_of_binary_lucas 22075185172169019638731049921993 3
    [2, 2, 2, 2063, 1337565752070347772584285623] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1337565752070347772584285623
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2786903827245650053311240128451928279 : Nat.Prime 2786903827245650053311240128451928279 := by
  apply prime_of_binary_lucas 2786903827245650053311240128451928279 3
    [2, 3, 53, 397, 22075185172169019638731049921993] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22075185172169019638731049921993
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
/-- Below the input cutoff, excluding indices 78 through 84 needs
only the local cube test at 38189. -/
theorem quartic_zero_short_index_ge_86_of_cube_exclusion (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hlo : 78 ≤ (n - 3) % (p - 1))
    (h38189 : ¬ (38189 : ℤ) ^ 3 ∣ rangeMoment ℤ 38189 3246062)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    86 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hl, hh, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  have hc := (admissible_prime_cube_class_iff_bernoulli p _ hp5 hl (by omega)
      he ((prime_square_dvd_moment_iff_bernoulli_num p _ (by omega)
        (by omega)).mpr hb)).mpr hcombo
  by_contra! h
  have hk : (n - 3) % (p - 1) = 78 ∨ (n - 3) % (p - 1) = 80 ∨
      (n - 3) % (p - 1) = 82 ∨ (n - 3) % (p - 1) = 84 := by
    rw [Nat.even_iff] at he
    omega
  have noLarge (hlarge : 2947939 ≤ p) : False := by
    have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
      (lt_min (by omega) (by omega)) hz
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 2947938 ≤ p - 1)).trans hnmin)
  have noSmall (hsmall : p < 10831) (hne : p ≠ 6263) : False :=
    hne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero n p hn ho hp hsmall hpn hz)
  have candidates (k : ℕ) (ps : List ℕ)
      (hprod : (bernoulliTableValue k).num.natAbs = ps.prod)
      (hprimes : ∀ q ∈ ps, q.Prime) (hk : (n - 3) % (p - 1) = k) : p ∈ ps := by
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [hprod] at ha
    exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
      (fun q hq => Nat.prime_iff.mp (hprimes q hq)) ha
  rcases hk with hk | hk | hk | hk
  · have hm := candidates 78 [13, 787388008575397, 33364652939596337, 1214698595111676682009391] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl
        · norm_num
        · exact prime_787388008575397
        · exact prime_33364652939596337
        · exact prime_1214698595111676682009391) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 80 [631, 10589, 5009593, 141795949, 969983603247099340617362338794263364709] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_5009593
        · exact prime_141795949
        · exact prime_969983603247099340617362338794263364709) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 82 [41, 4003, 38189, 267564809427749238542649199594159701256952090203379] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact prime_267564809427749238542649199594159701256952090203379) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · rw [hk] at hc
      exact h38189 hc
    · exact noLarge (by decide)
  · have hm := candidates 84 [233, 271, 68767, 167304204004064919523, 2786903827245650053311240128451928279] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact prime_167304204004064919523
        · exact prime_2786903827245650053311240128451928279) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact not_quartic_zero_of_three_dvd_short_index_add_three n 68767 hn ho
        (by decide) (by rw [hk]; decide) hz
    · exact noLarge (by decide)
    · exact noLarge (by decide)

set_option maxRecDepth 8192 in
private theorem prime_235145983 : Nat.Prime 235145983 := by
  apply prime_of_binary_lucas 235145983 3
    [2, 3, 47, 107, 7793] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_8421739537 : Nat.Prime 8421739537 := by
  apply prime_of_binary_lucas 8421739537 11
    [2, 2, 2, 2, 3, 7, 1409, 17789] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2334223 : Nat.Prime 2334223 := by
  apply prime_of_binary_lucas 2334223 3
    [2, 3, 3, 11, 11789] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_862190354475098580841381 : Nat.Prime 862190354475098580841381 := by
  apply prime_of_binary_lucas 862190354475098580841381 6
    [2, 2, 3, 3, 3, 5, 1151, 3593, 9887, 16729, 2334223] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2334223
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_55106746462900944858999853616201415371775632853403 : Nat.Prime 55106746462900944858999853616201415371775632853403 := by
  apply prime_of_binary_lucas 55106746462900944858999853616201415371775632853403 5
    [2, 3, 3, 421, 4259, 235145983, 8421739537, 862190354475098580841381] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_235145983
    · exact prime_8421739537
    · exact prime_862190354475098580841381
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1317161453956258384019814501134446230216181176462038507 : Nat.Prime 1317161453956258384019814501134446230216181176462038507 := by
  apply prime_of_binary_lucas 1317161453956258384019814501134446230216181176462038507 6
    [2, 17, 19, 37, 55106746462900944858999853616201415371775632853403] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_55106746462900944858999853616201415371775632853403
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2682679 : Nat.Prime 2682679 := by
  apply prime_of_binary_lucas 2682679 6
    [2, 3, 31, 14423] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_279649 : Nat.Prime 279649 := by
  apply prime_of_binary_lucas 279649 7
    [2, 2, 2, 2, 2, 3, 3, 971] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_490073686541 : Nat.Prime 490073686541 := by
  apply prime_of_binary_lucas 490073686541 2
    [2, 2, 5, 87623, 279649] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_279649
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_980147373083 : Nat.Prime 980147373083 := by
  apply prime_of_binary_lucas 980147373083 2
    [2, 490073686541] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_490073686541
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_418189 : Nat.Prime 418189 := by
  apply prime_of_binary_lucas 418189 2
    [2, 2, 3, 34849] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_652374841 : Nat.Prime 652374841 := by
  apply prime_of_binary_lucas 652374841 7
    [2, 2, 2, 3, 5, 13, 418189] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_418189
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5276407714009 : Nat.Prime 5276407714009 := by
  apply prime_of_binary_lucas 5276407714009 7
    [2, 2, 2, 3, 337, 652374841] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_652374841
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_778513 : Nat.Prime 778513 := by
  apply prime_of_binary_lucas 778513 5
    [2, 2, 2, 2, 3, 7, 7, 331] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1359283699 : Nat.Prime 1359283699 := by
  apply prime_of_binary_lucas 1359283699 2
    [2, 3, 3, 97, 778513] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_778513
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2068829789879 : Nat.Prime 2068829789879 := by
  apply prime_of_binary_lucas 2068829789879 13
    [2, 761, 1359283699] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1359283699
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4137659579759 : Nat.Prime 4137659579759 := by
  apply prime_of_binary_lucas 4137659579759 17
    [2, 2068829789879] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_2068829789879
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2730855322640941 : Nat.Prime 2730855322640941 := by
  apply prime_of_binary_lucas 2730855322640941 2
    [2, 2, 3, 5, 11, 4137659579759] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4137659579759
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_8269029916956769349 : Nat.Prime 8269029916956769349 := by
  apply prime_of_binary_lucas 8269029916956769349 2
    [2, 2, 757, 2730855322640941] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2730855322640941
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_16817833558899781780958369268034629067589 : Nat.Prime 16817833558899781780958369268034629067589 := by
  apply prime_of_binary_lucas 16817833558899781780958369268034629067589 2
    [2, 2, 17, 131, 43271, 5276407714009, 8269029916956769349] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5276407714009
    · exact prime_8269029916956769349
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_144758535645314601051245367593097770353888766846233719346409 : Nat.Prime 144758535645314601051245367593097770353888766846233719346409 := by
  apply prime_of_binary_lucas 144758535645314601051245367593097770353888766846233719346409 3
    [2, 2, 2, 11, 99793, 980147373083, 16817833558899781780958369268034629067589] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_980147373083
    · exact prime_16817833558899781780958369268034629067589
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1758317910439 : Nat.Prime 1758317910439 := by
  apply prime_of_binary_lucas 1758317910439 6
    [2, 3, 59, 63803, 77849] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_53254909 : Nat.Prime 53254909 := by
  apply prime_of_binary_lucas 53254909 6
    [2, 2, 3, 3, 3, 3, 3, 3, 7, 2609] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_655755813108953 : Nat.Prime 655755813108953 := by
  apply prime_of_binary_lucas 655755813108953 3
    [2, 2, 2, 67, 22973, 53254909] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_53254909
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_11245001 : Nat.Prime 11245001 := by
  apply prime_of_binary_lucas 11245001 3
    [2, 2, 2, 5, 5, 5, 5, 13, 173] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_22490003 : Nat.Prime 22490003 := by
  apply prime_of_binary_lucas 22490003 2
    [2, 11245001] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_11245001
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_27437803661 : Nat.Prime 27437803661 := by
  apply prime_of_binary_lucas 27437803661 2
    [2, 2, 5, 61, 22490003] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22490003
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1459421 : Nat.Prime 1459421 := by
  apply prime_of_binary_lucas 1459421 2
    [2, 2, 5, 43, 1697] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_122138943491 : Nat.Prime 122138943491 := by
  apply prime_of_binary_lucas 122138943491 2
    [2, 5, 8369, 1459421] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1459421
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_639434941 : Nat.Prime 639434941 := by
  apply prime_of_binary_lucas 639434941 2
    [2, 2, 3, 5, 17, 43, 61, 239] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_27113320368283 : Nat.Prime 27113320368283 := by
  apply prime_of_binary_lucas 27113320368283 2
    [2, 3, 37, 191, 639434941] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_639434941
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_154708606021422799 : Nat.Prime 154708606021422799 := by
  apply prime_of_binary_lucas 154708606021422799 3
    [2, 3, 3, 317, 27113320368283] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_27113320368283
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_87101825628357239962835879924612071097833 : Nat.Prime 87101825628357239962835879924612071097833 := by
  apply prime_of_binary_lucas 87101825628357239962835879924612071097833 5
    [2, 2, 2, 3, 7, 27437803661, 122138943491, 154708606021422799] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_27437803661
    · exact prime_122138943491
    · exact prime_154708606021422799
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_114235056976395285907903877182410450035599080871102397699 : Nat.Prime 114235056976395285907903877182410450035599080871102397699 := by
  apply prime_of_binary_lucas 114235056976395285907903877182410450035599080871102397699 2
    [2, 655755813108953, 87101825628357239962835879924612071097833] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · exact prime_655755813108953
    · exact prime_87101825628357239962835879924612071097833
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_228470113952790571815807754364820900071198161742204795399 : Nat.Prime 228470113952790571815807754364820900071198161742204795399 := by
  apply prime_of_binary_lucas 228470113952790571815807754364820900071198161742204795399 19
    [2, 114235056976395285907903877182410450035599080871102397699] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_114235056976395285907903877182410450035599080871102397699
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_377371 : Nat.Prime 377371 := by
  apply prime_of_binary_lucas 377371 2
    [2, 3, 3, 5, 7, 599] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_256973801419 : Nat.Prime 256973801419 := by
  apply prime_of_binary_lucas 256973801419 2
    [2, 3, 3, 37831, 377371] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_377371
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1765410015748531 : Nat.Prime 1765410015748531 := by
  apply prime_of_binary_lucas 1765410015748531 2
    [2, 3, 5, 229, 256973801419] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_256973801419
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_173406703 : Nat.Prime 173406703 := by
  apply prime_of_binary_lucas 173406703 5
    [2, 3, 7, 43, 96017] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_347507032813 : Nat.Prime 347507032813 := by
  apply prime_of_binary_lucas 347507032813 5
    [2, 2, 3, 167, 173406703] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_173406703
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_191711289834144589 : Nat.Prime 191711289834144589 := by
  apply prime_of_binary_lucas 191711289834144589 6
    [2, 2, 3, 31, 1483, 347507032813] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_347507032813
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_11122889 : Nat.Prime 11122889 := by
  apply prime_of_binary_lucas 11122889 3
    [2, 2, 2, 7, 198623] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_266949337 : Nat.Prime 266949337 := by
  apply prime_of_binary_lucas 266949337 5
    [2, 2, 2, 3, 11122889] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_11122889
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_271651 : Nat.Prime 271651 := by
  apply prime_of_binary_lucas 271651 2
    [2, 3, 5, 5, 1811] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_168966923 : Nat.Prime 168966923 := by
  apply prime_of_binary_lucas 168966923 2
    [2, 311, 271651] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_271651
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_337933847 : Nat.Prime 337933847 := by
  apply prime_of_binary_lucas 337933847 5
    [2, 168966923] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_168966923
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1208456331053837625850814281 : Nat.Prime 1208456331053837625850814281 := by
  apply prime_of_binary_lucas 1208456331053837625850814281 7
    [2, 2, 2, 3, 3, 3, 3, 5, 103, 137, 293, 266949337, 337933847] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_266949337
    · exact prime_337933847
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_888349899411924520646963716970410934405926688658379816136849989 : Nat.Prime 888349899411924520646963716970410934405926688658379816136849989 := by
  apply prime_of_binary_lucas 888349899411924520646963716970410934405926688658379816136849989 2
    [2, 2, 3, 181, 1765410015748531, 191711289834144589, 1208456331053837625850814281] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1765410015748531
    · exact prime_191711289834144589
    · exact prime_1208456331053837625850814281
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2459153 : Nat.Prime 2459153 := by
  apply prime_of_binary_lucas 2459153 3
    [2, 2, 2, 2, 17, 9041] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2560988336833 : Nat.Prime 2560988336833 := by
  apply prime_of_binary_lucas 2560988336833 5
    [2, 2, 2, 2, 2, 2, 3, 3, 42101, 105607] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4217126617741589575995641 : Nat.Prime 4217126617741589575995641 := by
  apply prime_of_binary_lucas 4217126617741589575995641 3
    [2, 2, 2, 5, 347, 7027, 16883, 2560988336833] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2560988336833
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_17836027817 : Nat.Prime 17836027817 := by
  apply prime_of_binary_lucas 17836027817 3
    [2, 2, 2, 31, 79, 883, 1031] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_3670789 : Nat.Prime 3670789 := by
  apply prime_of_binary_lucas 3670789 10
    [2, 2, 3, 11, 27809] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_14444184308228766803 : Nat.Prime 14444184308228766803 := by
  apply prime_of_binary_lucas 14444184308228766803 2
    [2, 17, 607, 2663, 71597, 3670789] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3670789
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_3577922013827274976860631840900289 : Nat.Prime 3577922013827274976860631840900289 := by
  apply prime_of_binary_lucas 3577922013827274976860631840900289 3
    [2, 2, 2, 2, 2, 2, 7, 31, 17836027817, 14444184308228766803] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17836027817
    · exact prime_14444184308228766803
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1500000 in
/-- Below the input cutoff, excluding indices 86 through 94 needs
only the cube tests at 21563 and 108023. -/
theorem quartic_zero_short_index_ge_96_of_cube_exclusions (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hlo : 86 ≤ (n - 3) % (p - 1))
    (h21563 : ¬ (21563 : ℤ) ^ 3 ∣ rangeMoment ℤ 21563 1919104)
    (h108023 : ¬ (108023 : ℤ) ^ 3 ∣ rangeMoment ℤ 108023 10262182)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    96 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hl, hh, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  have hc := (admissible_prime_cube_class_iff_bernoulli p _ hp5 hl (by omega)
      he ((prime_square_dvd_moment_iff_bernoulli_num p _ (by omega)
        (by omega)).mpr hb)).mpr hcombo
  by_contra! h
  have hk : (n - 3) % (p - 1) = 86 ∨ (n - 3) % (p - 1) = 88 ∨
      (n - 3) % (p - 1) = 90 ∨
      (n - 3) % (p - 1) = 92 ∨ (n - 3) % (p - 1) = 94 := by
    rw [Nat.even_iff] at he
    omega
  have noLarge (hlarge : 2947939 ≤ p) : False := by
    have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
      (lt_min (by omega) (by omega)) hz
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 2947938 ≤ p - 1)).trans hnmin)
  have noSmall (hsmall : p < 11003) (hne : p ≠ 6263) : False :=
    hne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n p hn ho hp hsmall hpn hz)
  have candidates (k : ℕ) (ps : List ℕ)
      (hprod : (bernoulliTableValue k).num.natAbs = ps.prod)
      (hprimes : ∀ q ∈ ps, q.Prime) (hk : (n - 3) % (p - 1) = k) : p ∈ ps := by
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [hprod] at ha
    exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
      (fun q hq => Nat.prime_iff.mp (hprimes q hq)) ha
  rcases hk with hk | hk | hk | hk | hk
  · have hm := candidates 86 [43, 541, 21563, 1317161453956258384019814501134446230216181176462038507] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact prime_1317161453956258384019814501134446230216181176462038507) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · rw [hk] at hc
      exact h21563 hc
    · exact noLarge (by decide)
  · have hm := candidates 88 [11, 307, 2682679, 144758535645314601051245367593097770353888766846233719346409] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_2682679
        · exact prime_144758535645314601051245367593097770353888766846233719346409) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact quartic_zero_short_index_ne_88_at_2682679 n hn ho hpn hbound hz hk
    · exact noLarge (by decide)
  · have hm := candidates 90 [5, 587, 1758317910439, 228470113952790571815807754364820900071198161742204795399] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_1758317910439
        · exact prime_228470113952790571815807754364820900071198161742204795399) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 92 [23, 587, 108023, 888349899411924520646963716970410934405926688658379816136849989] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact prime_888349899411924520646963716970410934405926688658379816136849989) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · rw [hk] at hc
      exact h108023 hc
    · exact noLarge (by decide)
  · have hm := candidates 94 [47, 467, 1499, 2459153, 4217126617741589575995641, 3577922013827274976860631840900289] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact prime_2459153
        · exact prime_4217126617741589575995641
        · exact prime_3577922013827274976860631840900289) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact quartic_zero_short_index_ne_94_at_2459153 n hn ho hpn hbound hz hk
    · exact noLarge (by decide)
    · exact noLarge (by decide)

set_option maxRecDepth 8192 in
private theorem prime_5769721 : Nat.Prime 5769721 := by
  apply prime_of_binary_lucas 5769721 7
    [2, 2, 2, 3, 3, 5, 11, 31, 47] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_34618327 : Nat.Prime 34618327 := by
  apply prime_of_binary_lucas 34618327 3
    [2, 3, 5769721] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5769721
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_7823741903 : Nat.Prime 7823741903 := by
  apply prime_of_binary_lucas 7823741903 5
    [2, 113, 34618327] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_34618327
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_8016191 : Nat.Prime 8016191 := by
  apply prime_of_binary_lucas 8016191 7
    [2, 5, 7, 13, 23, 383] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_480971461 : Nat.Prime 480971461 := by
  apply prime_of_binary_lucas 480971461 22
    [2, 2, 3, 5, 8016191] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8016191
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_46173260257 : Nat.Prime 46173260257 := by
  apply prime_of_binary_lucas 46173260257 5
    [2, 2, 2, 2, 2, 3, 480971461] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_480971461
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4155593423131 : Nat.Prime 4155593423131 := by
  apply prime_of_binary_lucas 4155593423131 10
    [2, 3, 3, 5, 46173260257] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_46173260257
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_24081616433957 : Nat.Prime 24081616433957 := by
  apply prime_of_binary_lucas 24081616433957 2
    [2, 2, 19, 97, 251, 599, 21727] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_10017952436526113 : Nat.Prime 10017952436526113 := by
  apply prime_of_binary_lucas 10017952436526113 3
    [2, 2, 2, 2, 2, 13, 24081616433957] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_24081616433957
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_3557783 : Nat.Prime 3557783 := by
  apply prime_of_binary_lucas 3557783 5
    [2, 577, 3083] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_7115567 : Nat.Prime 7115567 := by
  apply prime_of_binary_lucas 7115567 5
    [2, 3557783] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_3557783
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4226646799 : Nat.Prime 4226646799 := by
  apply prime_of_binary_lucas 4226646799 3
    [2, 3, 3, 3, 11, 7115567] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7115567
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_96454277809515481 : Nat.Prime 96454277809515481 := by
  apply prime_of_binary_lucas 96454277809515481 23
    [2, 2, 2, 3, 5, 19, 10009, 4226646799] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4226646799
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_100857587 : Nat.Prime 100857587 := by
  apply prime_of_binary_lucas 100857587 2
    [2, 19, 389, 6823] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_3882089 : Nat.Prime 3882089 := by
  apply prime_of_binary_lucas 3882089 11
    [2, 2, 2, 7, 181, 383] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1141334167 : Nat.Prime 1141334167 := by
  apply prime_of_binary_lucas 1141334167 5
    [2, 3, 7, 7, 3882089] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3882089
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_607109883452311 : Nat.Prime 607109883452311 := by
  apply prime_of_binary_lucas 607109883452311 3
    [2, 3, 5, 7, 17, 149, 1141334167] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1141334167
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6735480167773644873691271 : Nat.Prime 6735480167773644873691271 := by
  apply prime_of_binary_lucas 6735480167773644873691271 11
    [2, 5, 11, 100857587, 607109883452311] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_100857587
    · exact prime_607109883452311
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1671211 : Nat.Prime 1671211 := by
  apply prime_of_binary_lucas 1671211 2
    [2, 3, 3, 5, 31, 599] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_11035153 : Nat.Prime 11035153 := by
  apply prime_of_binary_lucas 11035153 5
    [2, 2, 2, 2, 3, 3, 197, 389] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_37960464301 : Nat.Prime 37960464301 := by
  apply prime_of_binary_lucas 37960464301 6
    [2, 2, 3, 5, 5, 11, 59, 241, 809] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_9215789693276607167 : Nat.Prime 9215789693276607167 := by
  apply prime_of_binary_lucas 9215789693276607167 5
    [2, 11, 11035153, 37960464301] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_11035153
    · exact prime_37960464301
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_294467 : Nat.Prime 294467 := by
  apply prime_of_binary_lucas 294467 2
    [2, 29, 5077] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5905399 : Nat.Prime 5905399 := by
  apply prime_of_binary_lucas 5905399 3
    [2, 3, 157, 6269] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_868755057689 : Nat.Prime 868755057689 := by
  apply prime_of_binary_lucas 868755057689 3
    [2, 2, 2, 7, 37, 71, 5905399] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5905399
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1737510115379 : Nat.Prime 1737510115379 := by
  apply prime_of_binary_lucas 1737510115379 2
    [2, 868755057689] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_868755057689
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_78535457215130801 : Nat.Prime 78535457215130801 := by
  apply prime_of_binary_lucas 78535457215130801 3
    [2, 2, 2, 2, 5, 5, 113, 1737510115379] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1737510115379
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_49259637758132062049629 : Nat.Prime 49259637758132062049629 := by
  apply prime_of_binary_lucas 49259637758132062049629 2
    [2, 2, 3, 3, 7, 19, 131, 78535457215130801] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_78535457215130801
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_21612953250068572134196473087071 : Nat.Prime 21612953250068572134196473087071 := by
  apply prime_of_binary_lucas 21612953250068572134196473087071 11
    [2, 5, 149, 294467, 49259637758132062049629] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_294467
    · exact prime_49259637758132062049629
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_9778263152874996218584617307180549616435599 : Nat.Prime 9778263152874996218584617307180549616435599 := by
  apply prime_of_binary_lucas 9778263152874996218584617307180549616435599 3
    [2, 3, 47, 197, 557, 14621, 21612953250068572134196473087071] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_21612953250068572134196473087071
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_28717943 : Nat.Prime 28717943 := by
  apply prime_of_binary_lucas 28717943 5
    [2, 11, 67, 19483] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_440465917 : Nat.Prime 440465917 := by
  apply prime_of_binary_lucas 440465917 5
    [2, 2, 3, 11, 23, 59, 2459] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_44998605923685461 : Nat.Prime 44998605923685461 := by
  apply prime_of_binary_lucas 44998605923685461 2
    [2, 2, 5, 83, 61543, 440465917] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_440465917
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5473097641062963040181761 : Nat.Prime 5473097641062963040181761 := by
  apply prime_of_binary_lucas 5473097641062963040181761 17
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5279, 44998605923685461] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_44998605923685461
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_65677171692755556482181133 : Nat.Prime 65677171692755556482181133 := by
  apply prime_of_binary_lucas 65677171692755556482181133 5
    [2, 2, 3, 5473097641062963040181761] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5473097641062963040181761
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1617097799 : Nat.Prime 1617097799 := by
  apply prime_of_binary_lucas 1617097799 7
    [2, 83, 131, 74363] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_241291 : Nat.Prime 241291 := by
  apply prime_of_binary_lucas 241291 2
    [2, 3, 3, 5, 7, 383] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_2295259 : Nat.Prime 2295259 := by
  apply prime_of_binary_lucas 2295259 3
    [2, 3, 7, 7, 37, 211] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_133125023 : Nat.Prime 133125023 := by
  apply prime_of_binary_lucas 133125023 5
    [2, 29, 2295259] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2295259
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_107950365053387823672371 : Nat.Prime 107950365053387823672371 := by
  apply prime_of_binary_lucas 107950365053387823672371 2
    [2, 5, 7, 5309, 9043, 241291, 133125023] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_241291
    · exact prime_133125023
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_23042751300238555664326843839908629 : Nat.Prime 23042751300238555664326843839908629 := by
  apply prime_of_binary_lucas 23042751300238555664326843839908629 2
    [2, 2, 3, 11, 1617097799, 107950365053387823672371] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1617097799
    · exact prime_107950365053387823672371
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_92171005200954222657307375359634517 : Nat.Prime 92171005200954222657307375359634517 := by
  apply prime_of_binary_lucas 92171005200954222657307375359634517 2
    [2, 2, 23042751300238555664326843839908629] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_23042751300238555664326843839908629
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_5161576291253436468809213020139532953 : Nat.Prime 5161576291253436468809213020139532953 := by
  apply prime_of_binary_lucas 5161576291253436468809213020139532953 5
    [2, 2, 2, 7, 92171005200954222657307375359634517] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_92171005200954222657307375359634517
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_503175397608024323584539371320514986481668897 : Nat.Prime 503175397608024323584539371320514986481668897 := by
  apply prime_of_binary_lucas 503175397608024323584539371320514986481668897 10
    [2, 2, 2, 2, 2, 3, 3, 31, 61, 179, 5161576291253436468809213020139532953] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5161576291253436468809213020139532953
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1783333 : Nat.Prime 1783333 := by
  apply prime_of_binary_lucas 1783333 5
    [2, 2, 3, 3, 49537] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_17833331 : Nat.Prime 17833331 := by
  apply prime_of_binary_lucas 17833331 2
    [2, 5, 1783333] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1783333
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_518217957797 : Nat.Prime 518217957797 := by
  apply prime_of_binary_lucas 518217957797 2
    [2, 2, 7, 11, 31, 71, 293, 2609] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_86023144558386407 : Nat.Prime 86023144558386407 := by
  apply prime_of_binary_lucas 86023144558386407 5
    [2, 7, 71, 167, 518217957797] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_518217957797
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_942749 : Nat.Prime 942749 := by
  apply prime_of_binary_lucas 942749 2
    [2, 2, 211, 1117] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_441146544881131 : Nat.Prime 441146544881131 := by
  apply prime_of_binary_lucas 441146544881131 14
    [2, 3, 3, 5, 11, 19, 24877, 942749] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_942749
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_57261703818660566063 : Nat.Prime 57261703818660566063 := by
  apply prime_of_binary_lucas 57261703818660566063 5
    [2, 64901, 441146544881131] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_441146544881131
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_299116358909830276447443337 : Nat.Prime 299116358909830276447443337 := by
  apply prime_of_binary_lucas 299116358909830276447443337 5
    [2, 2, 2, 3, 3, 72551, 57261703818660566063] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_57261703818660566063
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_892841 : Nat.Prime 892841 := by
  apply prime_of_binary_lucas 892841 3
    [2, 2, 2, 5, 13, 17, 101] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1785683 : Nat.Prime 1785683 := by
  apply prime_of_binary_lucas 1785683 2
    [2, 892841] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_892841
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_18402757 : Nat.Prime 18402757 := by
  apply prime_of_binary_lucas 18402757 5
    [2, 2, 3, 47, 67, 487] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4098711691 : Nat.Prime 4098711691 := by
  apply prime_of_binary_lucas 4098711691 7
    [2, 3, 3, 5, 887, 51343] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_8417841532399822926231891659 : Nat.Prime 8417841532399822926231891659 := by
  apply prime_of_binary_lucas 8417841532399822926231891659 2
    [2, 31249, 1785683, 18402757, 4098711691] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1785683
    · exact prime_18402757
    · exact prime_4098711691
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_1558313 : Nat.Prime 1558313 := by
  apply prime_of_binary_lucas 1558313 3
    [2, 2, 2, 7, 27827] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_776253902057299 : Nat.Prime 776253902057299 := by
  apply prime_of_binary_lucas 776253902057299 2
    [2, 3, 3, 7, 61, 64811, 1558313] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1558313
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6066239 : Nat.Prime 6066239 := by
  apply prime_of_binary_lucas 6066239 7
    [2, 139, 21821] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_12132479 : Nat.Prime 12132479 := by
  apply prime_of_binary_lucas 12132479 7
    [2, 6066239] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · norm_num
    · exact prime_6066239
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_22784795563 : Nat.Prime 22784795563 := by
  apply prime_of_binary_lucas 22784795563 2
    [2, 3, 313, 12132479] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12132479
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_820252640269 : Nat.Prime 820252640269 := by
  apply prime_of_binary_lucas 820252640269 6
    [2, 2, 3, 3, 22784795563] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_22784795563
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_96789811551743 : Nat.Prime 96789811551743 := by
  apply prime_of_binary_lucas 96789811551743 5
    [2, 59, 820252640269] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_820252640269
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_123049811187692325735193 : Nat.Prime 123049811187692325735193 := by
  apply prime_of_binary_lucas 123049811187692325735193 5
    [2, 2, 2, 3, 3, 23, 167, 4597, 96789811551743] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_96789811551743
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_6644689804135385589700423 : Nat.Prime 6644689804135385589700423 := by
  apply prime_of_binary_lucas 6644689804135385589700423 5
    [2, 3, 3, 3, 123049811187692325735193] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_123049811187692325735193
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4282231 : Nat.Prime 4282231 := by
  apply prime_of_binary_lucas 4282231 3
    [2, 3, 5, 349, 409] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_129977959 : Nat.Prime 129977959 := by
  apply prime_of_binary_lucas 129977959 6
    [2, 3, 11, 11, 179033] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_773117 : Nat.Prime 773117 := by
  apply prime_of_binary_lucas 773117 2
    [2, 2, 347, 557] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_4883397818206883 : Nat.Prime 4883397818206883 := by
  apply prime_of_binary_lucas 4883397818206883 6
    [2, 13, 4051, 59971, 773117] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_773117
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_29300386909241299 : Nat.Prime 29300386909241299 := by
  apply prime_of_binary_lucas 29300386909241299 2
    [2, 3, 4883397818206883] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_4883397818206883
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_128793216917398865130247740670691348156962769 : Nat.Prime 128793216917398865130247740670691348156962769 := by
  apply prime_of_binary_lucas 128793216917398865130247740670691348156962769 3
    [2, 2, 2, 2, 7, 29, 37, 761, 86353, 4282231, 129977959, 29300386909241299] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4282231
    · exact prime_129977959
    · exact prime_29300386909241299
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1500000 in
/-- Below the input cutoff, excluding indices 96 through 104 needs
only the square test at the cofactor 1671311. -/
theorem quartic_zero_short_index_ge_106_of_square_exclusion (n p : ℕ)
    [Fact p.Prime] (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime)
    (hp5 : 5 ≤ p) (hpn : p ∣ n) (hbound : n < 2947939 * 2947938)
    (hlo : 96 ≤ (n - 3) % (p - 1))
    (hres : ¬ (1671311 : ℤ) ^ 2 ∣ rangeMoment ℤ 1671311 1671208)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    106 ≤ (n - 3) % (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hl, hh, he, hb, hcombo⟩ := quartic_zero_bernoulli_combo_index n p hn ho hp5 hpn hz
  change Even ((n - 3) % (p - 1)) at he
  by_contra! h
  have hk : (n - 3) % (p - 1) = 96 ∨ (n - 3) % (p - 1) = 98 ∨
      (n - 3) % (p - 1) = 100 ∨
      (n - 3) % (p - 1) = 102 ∨ (n - 3) % (p - 1) = 104 := by
    rw [Nat.even_iff] at he
    omega
  have noLarge (hlarge : 2947939 ≤ p) : False := by
    have hnmin := quartic_zero_ge_prime_mul_pred_of_short_index_lt n p hn ho hcomp hp hpn
      (lt_min (by omega) (by omega)) hz
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul hlarge (by omega : 2947938 ≤ p - 1)).trans hnmin)
  have noSmall (hsmall : p < 11003) (hne : p ≠ 6263) : False :=
    hne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n p hn ho hp hsmall hpn hz)
  have candidates (k : ℕ) (ps : List ℕ)
      (hprod : (bernoulliTableValue k).num.natAbs = ps.prod)
      (hprimes : ∀ q ∈ ps, q.Prime) (hk : (n - 3) % (p - 1) = k) : p ∈ ps := by
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [hprod] at ha
    exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
      (fun q hq => Nat.prime_iff.mp (hprimes q hq)) ha
  rcases hk with hk | hk | hk | hk | hk
  · have hm := candidates 96 [7823741903, 4155593423131, 10017952436526113, 96454277809515481, 6735480167773644873691271] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact prime_7823741903
        · exact prime_4155593423131
        · exact prime_10017952436526113
        · exact prime_96454277809515481
        · exact prime_6735480167773644873691271) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact noLarge (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 98 [7, 7, 2857, 3221, 1671211, 9215789693276607167, 9778263152874996218584617307180549616435599] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact prime_1671211
        · exact prime_9215789693276607167
        · exact prime_9778263152874996218584617307180549616435599) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact quartic_zero_short_index_ne_98_at_1671211_of_square_test n hn ho hpn hbound hres hz hk
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 100 [263, 379, 28717943, 65677171692755556482181133, 503175397608024323584539371320514986481668897] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_28717943
        · exact prime_65677171692755556482181133
        · exact prime_503175397608024323584539371320514986481668897) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 102 [17, 59, 827, 17833331, 86023144558386407, 299116358909830276447443337, 8417841532399822926231891659] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact prime_17833331
        · exact prime_86023144558386407
        · exact prime_299116358909830276447443337
        · exact prime_8417841532399822926231891659) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
  · have hm := candidates 104 [13, 37, 776253902057299, 6644689804135385589700423, 128793216917398865130247740670691348156962769] (by decide +kernel) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact prime_776253902057299
        · exact prime_6644689804135385589700423
        · exact prime_128793216917398865130247740670691348156962769) hk
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact noSmall (by decide) (by decide)
    · exact noSmall (by decide) (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)
    · exact noLarge (by decide)

end OMA.A284760
