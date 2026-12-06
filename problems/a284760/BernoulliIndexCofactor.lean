import PrimeBatch11000

namespace OMA.A284760

open Finset

/-- Below twice the product of a prime and its predecessor, a short
index determines the cofactor up to one addition of the predecessor. -/
private theorem short_index_two_cofactors (n p k : ℕ)
    (hn : 3 ≤ n) (hp : 2 ≤ p) (hpn : p ∣ n) (hk : (n - 3) % (p - 1) = k)
    (hshort : k + 3 < p - 1) (hbound : n < p * (2 * (p - 1))) :
    n = p * (k + 3) ∨ n = p * ((p - 1) + (k + 3)) := by
  obtain ⟨t, ht⟩ := hpn
  have hpone : p ≡ 1 [MOD p - 1] := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.zero_add] using
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p - 1))).add_right 1)
  have hnt : n ≡ t [MOD p - 1] := by
    rw [ht]
    simpa only [one_mul] using hpone.mul_right t
  have hkn : k + 3 ≡ n [MOD p - 1] := by
    simpa only [hk, Nat.sub_add_cancel hn] using
      (Nat.mod_modEq (n - 3) (p - 1)).add_right 3
  have hclass : t % (p - 1) = k + 3 := by
    have hh := (hkn.trans hnt).symm
    change t % (p - 1) = (k + 3) % (p - 1) at hh
    simpa only [Nat.mod_eq_of_lt hshort] using hh
  have hsmall : t < 2 * (p - 1) := by
    by_contra! h
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul_left p h).trans_eq ht.symm)
  by_cases htlt : t < p - 1
  · have heq : t = k + 3 := by simpa only [Nat.mod_eq_of_lt htlt] using hclass
    exact Or.inl (ht.trans (congrArg (p * ·) heq))
  · rw [Nat.mod_eq_sub_mod (by omega : p - 1 ≤ t),
      Nat.mod_eq_of_lt (by omega : t - (p - 1) < p - 1)] at hclass
    have heq : t = (p - 1) + (k + 3) := by omega
    exact Or.inr (ht.trans (congrArg (p * ·) heq))

/-- The two possible cofactors at index 88 have forbidden small prime divisors. -/
theorem quartic_zero_short_index_ne_88_at_2682679 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hpn : 2682679 ∣ n)
    (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    (n - 3) % 2682678 ≠ 88 := by
  intro hk
  rcases short_index_two_cofactors n 2682679 88 (by omega) (by decide)
      hpn hk (by decide) (hbound.trans (by decide)) with h | h
  · have hd : 7 ∣ n := by rw [h]; decide
    have := eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n 7 hn ho (by norm_num)
      (by decide) hd hz
    omega
  · have hd : 1091 ∣ n := by rw [h]; decide
    have := eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n 1091 hn ho (by norm_num)
      (by decide) hd hz
    omega

/-- The two possible cofactors at index 94 have forbidden small prime divisors. -/
theorem quartic_zero_short_index_ne_94_at_2459153 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hpn : 2459153 ∣ n)
    (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    (n - 3) % 2459152 ≠ 94 := by
  intro hk
  rcases short_index_two_cofactors n 2459153 94 (by omega) (by decide)
      hpn hk (by decide) (hbound.trans (by decide)) with h | h
  · have hd : 97 ∣ n := by rw [h]; decide
    have := eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n 97 hn ho (by norm_num)
      (by decide) hd hz
    omega
  · have hd : 13 ∣ n := by rw [h]; decide
    have := eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n 13 hn ho (by norm_num)
      (by decide) hd hz
    omega

/-- At index 98 the prime 1671211 allows four cofactors below the
input cutoff. Three have forbidden small prime divisors. -/
theorem quartic_zero_eq_of_short_index_98_at_1671211 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hpn : 1671211 ∣ n)
    (hbound : n < 2947939 * 2947938)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2))
    (hk : (n - 3) % 1671210 = 98) : n = 1671211 * 1671311 := by
  obtain ⟨t, ht⟩ := hpn
  have hnt : n ≡ t [MOD 1671210] := by
    rw [ht]
    simpa only [one_mul] using
      (show 1671211 ≡ 1 [MOD 1671210] by decide).mul_right t
  have hkn : 101 ≡ n [MOD 1671210] := by
    simpa only [hk, Nat.sub_add_cancel (by omega : 3 ≤ n)] using
      (Nat.mod_modEq (n - 3) 1671210).add_right 3
  have hclass : t % 1671210 = 101 := (hkn.trans hnt).symm
  have hsmall : t < 4 * 1671210 := by omega
  have hcases : t = 101 ∨ t = 1671311 ∨ t = 3342521 ∨ t = 5013731 := by omega
  have exclude (q : ℕ) (hp : q.Prime) (hlt : q < 11003) (hne : q ≠ 6263)
      (hd : q ∣ n) : False :=
    hne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n q hn ho hp hlt hd hz)
  rcases hcases with h | h | h | h
  · exact (exclude 101 (by norm_num) (by decide) (by decide) (by rw [ht, h]; decide)).elim
  · exact ht.trans (congrArg (1671211 * ·) h)
  · exact (exclude 7 (by decide) (by decide) (by decide) (by rw [ht, h]; decide)).elim
  · exact (exclude 103 (by norm_num) (by decide) (by decide) (by rw [ht, h]; decide)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem prime_1671311 : Nat.Prime 1671311 := by
  norm_num

/-- For the remaining index 98 case, the larger prime supplies a
square-moment obstruction at exponent 1671208. -/
theorem quartic_zero_short_index_ne_98_at_1671211_of_square_test (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hpn : 1671211 ∣ n)
    (hbound : n < 2947939 * 2947938)
    (hres : ¬ (1671311 : ℤ) ^ 2 ∣ rangeMoment ℤ 1671311 1671208)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    (n - 3) % 1671210 ≠ 98 := by
  intro hk
  let : Fact (Nat.Prime 1671311) := ⟨prime_1671311⟩
  have heq := quartic_zero_eq_of_short_index_98_at_1671211 n hn ho hpn hbound hz hk
  have hqn : 1671311 ∣ n := by rw [heq]; exact dvd_mul_left _ _
  have hc := ((prime_obstructions_of_quartic_zero n (by omega) ho hz).2
    1671311 Fact.out hqn).2
  have hs := (pow_dvd_pow (1671311 : ℤ) (by decide : 2 ≤ 3)).trans hc
  rw [heq] at hs
  exact hres ((semiprime_large_factor_square_test 1671211 1671311 (by decide) (by decide)).mp hs)

end OMA.A284760
