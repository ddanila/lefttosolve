import Prime6263Direct

namespace OMA.A284760

open Finset

/-- An Euler test returning -1 forces an odd number of prime factors
returning -1, counted with multiplicity. -/
private theorem odd_negative_euler_prime_factors (p m e : ℕ) [Fact p.Prime]
    (he : 0 < e) (hperiod : e * 2 = p - 1) (hsign : (-1 : ZMod p) ≠ 1)
    (hm : (m : ZMod p) ^ e = -1) :
    Odd (m.primeFactorsList.filter fun (q : ℕ) => (q : ZMod p) ^ e == -1).length := by
  let R := ZMod p
  have hm0 : (m : R) ≠ 0 := by
    intro hz
    rw [hz, zero_pow he.ne'] at hm
    exact (by simp : (0 : R) ≠ -1) hm
  have hnonzero : ∀ q ∈ m.primeFactorsList, (q : R) ≠ 0 := by
    intro q hq hz
    exact hm0 ((ZMod.natCast_eq_zero_iff _ _).mpr
      (((ZMod.natCast_eq_zero_iff _ _).mp hz).trans (Nat.dvd_of_mem_primeFactorsList hq)))
  have hprod (xs : List ℕ) (hxs : ∀ q ∈ xs, (q : R) ≠ 0) :
      (xs.prod : R) ^ e = (-1 : R) ^
        (xs.filter fun (q : ℕ) => (q : R) ^ e == -1).length := by
    induction xs with
    | nil => simp
    | cons q qs ih =>
      have hq := hxs q (by simp)
      have hq2 : ((q : R) ^ e) ^ 2 = 1 := by
        rw [← pow_mul, hperiod]
        exact ZMod.pow_card_sub_one_eq_one hq
      have hqs := ih (fun r hr => hxs r (by simp [hr]))
      rw [List.prod_cons, Nat.cast_mul, mul_pow, hqs]
      rcases sq_eq_one_iff.mp hq2 with hpos | hneg
      · simp [hpos, Ne.symm hsign]
      · simp [hneg, pow_succ']
  have hm_nat : m ≠ 0 := by
    intro hz
    exact hm0 (by rw [hz, Nat.cast_zero])
  have h := hprod m.primeFactorsList hnonzero
  rw [Nat.prod_primeFactorsList hm_nat, hm] at h
  exact (neg_one_pow_eq_neg_one_iff_odd hsign).mp h.symm

private theorem cofactor_class_6263 (m : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hd : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2)) :
    m ≡ 3289 [MOD 6262] := by
  have hc := quartic_zero_6263_class (6263 * m) hn ho (dvd_mul_right _ _) hd
  have hleft : 6263 * m ≡ m [MOD 6262] := by
    simpa only [one_mul] using (show 6263 ≡ 1 [MOD 6262] by decide).mul_right m
  exact hleft.symm.trans hc

/-- In a quartic zero divisible by 6263, the cofactor has an odd
number of negative Euler factors at each of 31 and 101. -/
theorem cofactor_prime_factor_parities_of_quartic_zero_6263 (m : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hd : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2)) :
    Odd (m.primeFactorsList.filter fun (q : ℕ) => (q : ZMod 31) ^ 15 == -1).length ∧
      Odd (m.primeFactorsList.filter fun (q : ℕ) => (q : ZMod 101) ^ 50 == -1).length := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hmod := cofactor_class_6263 m hn ho hd
  have h31 := (ZMod.natCast_eq_natCast_iff _ _ 31).mpr (hmod.of_dvd (by decide : 31 ∣ 6262))
  have h101 := (ZMod.natCast_eq_natCast_iff _ _ 101).mpr (hmod.of_dvd (by decide : 101 ∣ 6262))
  exact ⟨odd_negative_euler_prime_factors 31 m 15 (by decide) (by decide) (by decide)
      (by rw [h31]; decide +kernel),
    odd_negative_euler_prime_factors 101 m 50 (by decide) (by decide) (by decide)
      (by rw [h101]; decide +kernel)⟩

/-- If a block in the cofactor is an a-th power, divisors of a
impose residue tests on the complementary block. -/
theorem cofactor_complement_euler_test_of_quartic_zero_6263
    (c m a p d : ℕ) [Fact p.Prime] (ha : 0 < a) (hp : p ∣ 6262)
    (hdp : d ∣ p - 1) (hda : d ∣ a)
    (hn : 7 ≤ 6263 * (c * m ^ a)) (ho : Odd (6263 * (c * m ^ a)))
    (hd : (6263 * (c * m ^ a)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (c * m ^ a)), i ^ (6263 * (c * m ^ a) - 2)) :
    (c : ZMod p) ^ ((p - 1) / d) = (↑(3289 : ℕ) : ZMod p) ^ ((p - 1) / d) := by
  let R := ZMod p
  have he := (ZMod.natCast_eq_natCast_iff _ _ p).mpr ((cofactor_class_6263 (c * m ^ a) hn ho hd).of_dvd hp)
  have hpow : (c : R) * (m : R) ^ a = (↑(3289 : ℕ) : R) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using he
  have hc0 : (↑(3289 : ℕ) : R) ≠ 0 := by
    intro hz
    have hz' := ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hpdvd := Nat.dvd_gcd hz' hp
    rw [show (3289 : ℕ).gcd 6262 = 1 by decide] at hpdvd
    exact (Fact.out : p.Prime).not_dvd_one hpdvd
  have hm : (m : R) ≠ 0 := by
    intro hz
    rw [hz, zero_pow ha.ne', mul_zero] at hpow
    exact hc0 hpow.symm
  obtain ⟨b, hb⟩ := hda
  have hexp : a * ((p - 1) / d) = (p - 1) * b := calc
    _ = (d * b) * ((p - 1) / d) := congrArg (· * ((p - 1) / d)) hb
    _ = _ := by rw [mul_comm d b, mul_assoc, Nat.mul_div_cancel' hdp, mul_comm]
  have hunit : (m : R) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm
  rw [← hpow, mul_pow, ← pow_mul, hexp, pow_mul, hunit, one_pow, mul_one]

/-- Possible residues of the complementary block when the cofactor
contains a fifth power. -/
def fifthPowerComplementResidues6263 : Finset ℕ :=
  (range 6262).filter fun c : ℕ =>
    c.Coprime 6262 ∧
      (c : ZMod 31) ^ 6 = (↑(3289 : ℕ) : ZMod 31) ^ 6 ∧
      (c : ZMod 101) ^ 20 = (↑(3289 : ℕ) : ZMod 101) ^ 20

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem card_fifthPowerComplementResidues6263 :
    fifthPowerComplementResidues6263.card = 120 := by decide +kernel

/-- At most 120 classes modulo 6262 can complement a fifth power. -/
theorem cofactor_fifth_power_complement_of_quartic_zero_6263 (c m : ℕ)
    (hn : 7 ≤ 6263 * (c * m ^ 5)) (ho : Odd (6263 * (c * m ^ 5)))
    (hd : (6263 * (c * m ^ 5)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (c * m ^ 5)), i ^ (6263 * (c * m ^ 5) - 2)) :
    c % 6262 ∈ fifthPowerComplementResidues6263 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have he := cofactor_class_6263 (c * m ^ 5) hn ho hd
  have hcop : (c * m ^ 5).Coprime 6262 :=
    he.gcd_eq.trans (by decide : (3289 : ℕ).gcd 6262 = 1)
  have hcopc := hcop.of_dvd_left (dvd_mul_right c (m ^ 5))
  have hmod := Nat.mod_modEq c 6262
  have h31 := (ZMod.natCast_eq_natCast_iff _ _ 31).mpr (hmod.of_dvd (by decide : 31 ∣ 6262))
  have h101 := (ZMod.natCast_eq_natCast_iff _ _ 101).mpr (hmod.of_dvd (by decide : 101 ∣ 6262))
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), hmod.gcd_eq.trans hcopc, ?_, ?_⟩
  · rw [h31]
    exact cofactor_complement_euler_test_of_quartic_zero_6263 c m 5 31 5
      (by decide) (by decide) (by decide) (by decide) hn ho hd
  · rw [h101]
    exact cofactor_complement_euler_test_of_quartic_zero_6263 c m 5 101 5
      (by decide) (by decide) (by decide) (by decide) hn ho hd

/-- A nontrivial character of the cofactor must be carried by a
prime-power factor whose multiplicity does not absorb the character. -/
theorem cofactor_has_nontrivial_character_factor (m p d : ℕ) [Fact p.Prime]
    (hp : p ∣ 6262) (hdp : d ∣ p - 1)
    (htarget : (3289 : ZMod p) ^ ((p - 1) / d) ≠ 1)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2)) :
    ∃ q ∈ m.primeFactors, ¬ d ∣ m.factorization q ∧
      (q : ZMod p) ^ (m.factorization q * ((p - 1) / d)) ≠ 1 := by
  let e := (p - 1) / d
  have hm0 : m ≠ 0 := by omega
  have hc := cofactor_class_6263 m hn ho hz
  have hcast : (m : ZMod p) = (3289 : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hc.of_dvd hp)
  have hcop : m.Coprime 6262 := hc.gcd_eq.trans (by decide)
  have hnonone : (m : ZMod p) ^ e ≠ 1 := by rwa [hcast]
  have hfactor : ∃ q ∈ m.primeFactors, (q : ZMod p) ^ (m.factorization q * e) ≠ 1 := by
    by_contra! h
    apply hnonone
    have hprod : (m : ZMod p) = ∏ q ∈ m.primeFactors, (q : ZMod p) ^ m.factorization q := by
      simpa only [Nat.cast_prod, Nat.cast_pow] using
        congrArg (fun x : ℕ => (x : ZMod p)) (Nat.prod_primeFactors_pow_factorization hm0)
    rw [hprod, ← Finset.prod_pow]
    simp only [← pow_mul]
    exact Finset.prod_eq_one h
  obtain ⟨q, hq, hchar⟩ := hfactor
  refine ⟨q, hq, ?_, hchar⟩
  rintro ⟨a, ha⟩
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro hzero
    have hpdq := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hpdm := hpdq.trans (Nat.mem_primeFactors.mp hq).2.1
    have hg := Nat.dvd_gcd hpdm hp
    rw [hcop.gcd_eq_one] at hg
    exact (Fact.out : p.Prime).not_dvd_one hg
  have he : d * e = p - 1 := Nat.mul_div_cancel' hdp
  apply hchar
  rw [ha, mul_comm d a, mul_assoc, he, mul_comm a, pow_mul,
    ZMod.pow_card_sub_one_eq_one hq0, one_pow]

/-- At least one prime-power factor carries each of the order-three,
order-five and order-four components of the surviving cofactor class. -/
theorem cofactor_has_order_component_factors (m : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2)) :
    (∃ q ∈ m.primeFactors, ¬ 3 ∣ m.factorization q ∧
      (q : ZMod 31) ^ (m.factorization q * 10) ≠ 1) ∧
    (∃ q ∈ m.primeFactors, ¬ 5 ∣ m.factorization q ∧
      (q : ZMod 31) ^ (m.factorization q * 6) ≠ 1) ∧
    (∃ q ∈ m.primeFactors, ¬ 2 ∣ m.factorization q ∧
      (q : ZMod 101) ^ (m.factorization q * 50) ≠ 1) := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact ⟨cofactor_has_nontrivial_character_factor m 31 3 (by decide) (by decide)
      (by decide +kernel) hn ho hz,
    cofactor_has_nontrivial_character_factor m 31 5 (by decide) (by decide)
      (by decide +kernel) hn ho hz,
    cofactor_has_nontrivial_character_factor m 101 2 (by decide) (by decide)
      (by decide +kernel) hn ho hz⟩

end OMA.A284760
