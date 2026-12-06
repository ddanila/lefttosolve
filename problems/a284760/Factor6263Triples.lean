import ModularSumBlocks
-- Generate the next three certificates with generate_modular_sum.py
-- using the modulus, index and prime in each module name and
-- --block-size 1024 --blocks-per-module 4.
import ModularSum89624089_740_9467
import ModularSum93334921_6770_9661
import ModularSum98148649_872_9907
import PrimeBatch9200
import BernoulliTriples
import Prime6263Direct

namespace OMA.A284760

open Finset

set_option maxRecDepth 32768

private theorem cube_dvd_of_moment_eq_zero (p k : ℕ)
    (h : rangeMoment (ZMod (p ^ 3)) p k = 0) : (p : ℤ) ^ 3 ∣ rangeMoment ℤ p k := by
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom (ZMod (p ^ 3)) _ = 0
  simpa only [rangeMoment, map_sum, map_pow, map_natCast] using h

/-- The survivor row at 6263 satisfies the entire Bernoulli cube test. -/
theorem bernoulliCubeAdmissible_6263_3286 : bernoulliCubeAdmissible 6263 3286 := by
  let : Fact (Nat.Prime 6263) := ⟨by norm_num⟩
  have hc := cube_dvd_of_moment_eq_zero 6263 20599004 cube_moment_6263_3289
  have hs := (semiprime_large_factor_square_test 3289 6263 (by decide) (by decide)).mp
    ((pow_dvd_pow (6263 : ℤ) (by decide : 2 ≤ 3)).trans hc)
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · exact (prime_square_dvd_moment_iff_bernoulli_num 6263 3286 (by decide) (by decide)).mp hs
  · exact (admissible_prime_cube_class_iff_bernoulli 6263 3286
      (by decide) (by decide) (by decide) (by decide) hs).mp hc

/-- On the three-distinct-prime branch at 6263, the first Bernoulli
test can be replaced by the exact residue class of the cofactor. -/
theorem quartic_zero_three_primes_at_6263_iff (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hpq : 6263 < q) (hqr : q < r) :
    (6263 * q * r) ^ 4 ∣ (∑ i ∈ Ico 1 (6263 * q * r), i ^ (6263 * q * r - 2)) ↔
      q * r ≡ 3289 [MOD 6262] ∧
        bernoulliCubeAdmissible q ((6263 * r - 3) % (q - 1)) ∧
        bernoulliCubeAdmissible r ((6263 * q - 3) % (r - 1)) := by
  have hiff := quartic_zero_three_distinct_primes_iff_bernoulli 6263 q r
    (by norm_num) hq hr (by decide) hpq hqr
  constructor
  · intro hd
    have hn : 7 ≤ 6263 * q * r :=
      (by decide : 7 ≤ 6263 * 1 * 1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq.one_le) hr.one_le)
    have ho := ((show Odd 6263 by decide).mul (hq.odd_of_ne_two (by omega))).mul
      (hr.odd_of_ne_two (by omega))
    have hc := quartic_zero_6263_class (6263 * q * r) hn ho
      ((dvd_mul_right _ _).trans (dvd_mul_right _ _)) hd
    have hleft : 6263 * q * r ≡ q * r [MOD 6262] := by
      simpa only [Nat.mul_assoc, one_mul] using
        (show 6263 ≡ 1 [MOD 6262] by decide).mul_right (q * r)
    exact ⟨hleft.symm.trans hc, (hiff.mp hd).2⟩
  · rintro ⟨hc, hqk, hrk⟩
    have hprod : 3 ≤ q * r := by
      exact (by decide : 3 ≤ 3 * 1).trans (Nat.mul_le_mul (by omega) hr.one_le)
    have hk := hc.sub hprod (by decide : 3 ≤ 3289) (Nat.ModEq.refl 3)
    change (q * r - 3) % 6262 = 3286 at hk
    exact hiff.mpr ⟨hk.symm ▸ bernoulliCubeAdmissible_6263_3286, hqk, hrk⟩

/-- The factor beside 6263 and q can be any cofactor coprime to q−1.
Its reduced index at q must satisfy both gcd and shared-residue tests. -/
theorem cofactor_index_constraints_at_6263 (q r : ℕ) (hq : q.Prime)
    (hcop : (q - 1).Coprime r) (hn : 7 ≤ 6263 * q * r) (ho : Odd (6263 * q * r))
    (hd : (6263 * q * r) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * q * r), i ^ (6263 * q * r - 2)) :
    let k := (6263 * r - 3) % (q - 1)
    (k + 3).gcd (q - 1) = (6263 : ℕ).gcd (q - 1) ∧
      k + 3 ≡ 3289 [MOD (q - 1).gcd 6262] := by
  let k := (6263 * r - 3) % (q - 1)
  have hc := quartic_zero_6263_class (6263 * q * r) hn ho
    ((dvd_mul_right _ _).trans (dvd_mul_right _ _)) hd
  have hleft : 6263 * q * r ≡ q * r [MOD 6262] := by
    simpa only [Nat.mul_assoc, one_mul] using
      (show 6263 ≡ 1 [MOD 6262] by decide).mul_right (q * r)
  have hclass := hleft.symm.trans hc
  have hr : 1 ≤ r := by
    by_contra! h
    have hz : r = 0 := by omega
    simp [hz] at hn
  have hprod : 3 ≤ 6263 * r :=
    (by decide : 3 ≤ 6263 * 1).trans (Nat.mul_le_mul_left _ hr)
  have hk : k + 3 ≡ 6263 * r [MOD q - 1] := by
    simpa only [k, Nat.sub_add_cancel hprod] using
      (Nat.mod_modEq (6263 * r - 3) (q - 1)).add_right 3
  have hg := hk.gcd_eq
  rw [Nat.gcd_comm (6263 * r), Nat.mul_comm 6263 r,
    Nat.gcd_mul_right_right_of_gcd_eq_one hcop, Nat.gcd_comm (q - 1)] at hg
  refine ⟨hg, ?_⟩
  let d := (q - 1).gcd 6262
  have hq1 : q ≡ 1 [MOD d] :=
    (((Nat.modEq_iff_dvd' hq.one_le).mpr (dvd_refl (q - 1))).symm).of_dvd (Nat.gcd_dvd_left _ _)
  have hp1 : 6263 ≡ 1 [MOD d] :=
    (show 6263 ≡ 1 [MOD 6262] by decide).of_dvd (Nat.gcd_dvd_right _ _)
  have h₁ : 6263 * r ≡ r [MOD d] := by simpa only [one_mul] using hp1.mul_right r
  have h₂ : q * r ≡ r [MOD d] := by simpa only [one_mul] using hq1.mul_right r
  exact ((hk.of_dvd (Nat.gcd_dvd_left _ _)).trans h₁).trans
    (h₂.symm.trans (hclass.of_dvd (Nat.gcd_dvd_right _ _)))

/-- At three distinct primes the complementary prime is automatically
coprime to the middle prime minus one. -/
theorem middle_index_constraints_of_quartic_zero_three_primes_at_6263 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hpq : 6263 < q) (hqr : q < r)
    (hd : (6263 * q * r) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * q * r), i ^ (6263 * q * r - 2)) :
    let k := (6263 * r - 3) % (q - 1)
    (k + 3).gcd (q - 1) = (6263 : ℕ).gcd (q - 1) ∧
      k + 3 ≡ 3289 [MOD (q - 1).gcd 6262] := by
  have hcop : (q - 1).Coprime r := (hr.coprime_iff_not_dvd.mpr fun h =>
    (by omega : ¬ r ≤ q - 1) (Nat.le_of_dvd (by omega : 0 < q - 1) h)).symm
  have hn : 7 ≤ 6263 * q * r :=
    (by decide : 7 ≤ 6263 * 1 * 1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq.one_le) hr.one_le)
  have ho := ((show Odd 6263 by decide).mul (hq.odd_of_ne_two (by omega))).mul
    (hr.odd_of_ne_two (by omega))
  exact cofactor_index_constraints_at_6263 q r hq hcop hn ho hd

/-- The finite largest-prime candidates for fixed second prime q,
filtered by the inexpensive congruence and gcd tests. -/
def largestPrimeCandidates6263 (q : ℕ) : Finset ℕ :=
  (((Ioc q (6263 * q)).filter Nat.Prime) ∪
    (bernoulli (6263 * q - 3)).num.natAbs.primeFactors).filter fun r =>
      let k := (6263 * r - 3) % (q - 1)
      q < r ∧ q * r ≡ 3289 [MOD 6262] ∧
        (k + 3).gcd (q - 1) = (6263 : ℕ).gcd (q - 1) ∧
        k + 3 ≡ 3289 [MOD (q - 1).gcd 6262]

/-- For fixed q, the three-prime branch at 6263 is equivalent to
checking the two Bernoulli conditions on the filtered finite set. -/
theorem three_primes_at_6263_iff_filtered_candidates (q : ℕ)
    (hq : q.Prime) (hpq : 6263 < q) :
    (∃ r : ℕ, r.Prime ∧ q < r ∧
      (6263 * q * r) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * q * r), i ^ (6263 * q * r - 2)) ↔
    ∃ r ∈ largestPrimeCandidates6263 q,
      bernoulliCubeAdmissible q ((6263 * r - 3) % (q - 1)) ∧
        bernoulliCubeAdmissible r ((6263 * q - 3) % (r - 1)) := by
  constructor
  · rintro ⟨r, hr, hqr, hd⟩
    obtain ⟨hc, hqk, hrk⟩ := (quartic_zero_three_primes_at_6263_iff q r hq hr hpq hqr).mp hd
    obtain ⟨hg, hshared⟩ := middle_index_constraints_of_quartic_zero_three_primes_at_6263 q r hq hr hpq hqr hd
    have hm : r ∈ ((Ioc q (6263 * q)).filter Nat.Prime) ∪
        (bernoulli (6263 * q - 3)).num.natAbs.primeFactors := by
      by_cases h : r ≤ 6263 * q
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqr, h⟩, hr⟩))
      · have ho := (show Odd 6263 by decide).mul (hq.odd_of_ne_two (by omega))
        have hprod : 5 ≤ 6263 * q :=
          (by decide : 5 ≤ 6263 * 1).trans (Nat.mul_le_mul_left _ hq.one_le)
        rcases mem_union.mp (prime_mem_cofactor_candidates (6263 * q) r ho hr hprod hd) with hl | hl
        · exact (h (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hl).1))).elim
        · exact mem_union.mpr (Or.inr hl)
    exact ⟨r, mem_filter.mpr ⟨hm, hqr, hc, hg, hshared⟩, hqk, hrk⟩
  · rintro ⟨r, hm, hqk, hrk⟩
    obtain ⟨hm, hqr, hc, _, _⟩ := mem_filter.mp hm
    have hr : r.Prime := by
      rcases mem_union.mp hm with hl | hl
      · exact (mem_filter.mp hl).2
      · exact Nat.prime_of_mem_primeFactors hl
    exact ⟨r, hr, hqr, (quartic_zero_three_primes_at_6263_iff q r hq hr hpq hqr).mpr ⟨hc, hqk, hrk⟩⟩

/-- The first representative of the partner's residue at or above the floor. -/
def partnerAtLeast (floor q : ℕ) : ℕ :=
  floor + ((3289 * (q : ZMod 6262)⁻¹ - floor : ZMod 6262).val)

/-- The surviving class determines every possible partner above the floor
as a translate of the first representative by a multiple of 6262. -/
theorem eq_partnerAtLeast_add (floor q r : ℕ) (hlo : floor ≤ r)
    (hclass : q * r ≡ 3289 [MOD 6262]) :
    r = partnerAtLeast floor q + 6262 * ((r - floor) / 6262) := by
  have hprod : (q * r).Coprime 6262 := hclass.gcd_eq.trans (by decide)
  have hcop := hprod.of_dvd_left (dvd_mul_right q r)
  have he := (ZMod.natCast_eq_natCast_iff _ _ 6262).mpr hclass
  rw [Nat.cast_mul] at he
  have hu := ZMod.coe_mul_inv_eq_one q hcop
  have hr : (r : ZMod 6262) = 3289 * (q : ZMod 6262)⁻¹ := by
    calc
      (r : ZMod 6262) = ((q : ZMod 6262) * r) * (q : ZMod 6262)⁻¹ := by
        rw [mul_comm (q : ZMod 6262) (r : ZMod 6262), mul_assoc, hu, mul_one]
      _ = _ := by rw [he]; rfl
  have hdiff : ((r - floor : ℕ) : ZMod 6262) = 3289 * (q : ZMod 6262)⁻¹ - floor := by
    rw [Nat.cast_sub hlo, hr]
  have hv := congrArg ZMod.val hdiff
  rw [ZMod.val_natCast] at hv
  unfold partnerAtLeast
  have heq := Nat.mod_add_div (r - floor) 6262
  omega

/-- A product bound limits the number of partners that need checking. -/
theorem exists_partner_slot_of_mul_lt (floor q r slots : ℕ)
    (hq : floor ≤ q) (hr : floor ≤ r)
    (hlt : q * r < floor * (floor + 6262 * slots))
    (hclass : q * r ≡ 3289 [MOD 6262]) :
    ∃ i : Fin slots, r = partnerAtLeast floor q + 6262 * i.val := by
  have hrhi : r < floor + 6262 * slots := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul hq h)) hlt
  refine ⟨⟨(r - floor) / 6262, by omega⟩, ?_⟩
  exact eq_partnerAtLeast_add floor q r hr hclass

/-- The unique representative of the partner's residue in [9203, 15465). -/
def partnerAbove9203 (q : ℕ) : ℕ :=
  partnerAtLeast 9203 q

/-- A pair in the surviving class fixes its partner inside this interval. -/
theorem eq_partnerAbove9203 (q r : ℕ) (hlo : 9203 ≤ r) (hhi : r < 15465)
    (hclass : q * r ≡ 3289 [MOD 6262]) : r = partnerAbove9203 q := by
  have he := eq_partnerAtLeast_add 9203 q r hlo hclass
  rw [Nat.div_eq_of_lt (by omega : r - 9203 < 6262), mul_zero, add_zero] at he
  exact he

private def smallPairDivisors : List ℕ :=
  [0, 5, 3, 0, 61, 3, 5, 13, 3, 3, 23, 3, 3, 11, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 11, 19, 3, 0, 47, 3,
   59, 5, 3, 13, 73, 3, 5, 0, 3, 0, 0, 3, 37, 7, 3, 5, 5, 3, 17, 71, 3, 5, 41, 3, 0, 67, 3, 7, 0, 3,
   0, 5, 3, 19, 7, 3, 5, 0, 3, 0, 13, 3, 13, 3, 3, 47, 5, 3, 7, 11, 3, 5, 17, 3, 0, 7, 3, 0, 83, 3,
   11, 5, 3, 41, 0, 3, 5, 0, 3, 7, 3, 3, 23, 97, 3, 0, 5, 3, 0, 0, 3, 5, 11, 3, 0, 0, 3, 0, 0, 3, 7,
   5, 3, 11, 13, 3, 5, 7, 3, 0, 0, 3, 0, 17, 3, 0, 5, 3, 0, 19, 3, 5, 53, 3, 0, 11, 3, 0, 7, 3, 13,
   5, 3, 37, 0, 3, 5, 31, 3, 7, 89, 3, 7, 13, 3, 0, 5, 3, 3, 7, 3, 5, 0, 3, 0, 41, 3, 19, 11, 3, 73,
   5, 3, 7, 17, 3, 5, 61, 3, 11, 7, 3, 0, 43, 3, 53, 5, 3, 29, 0, 3, 5, 13, 3, 7, 0, 3, 59, 0, 3, 0,
   5, 3, 0, 0, 3, 5, 23, 3, 31, 0, 3, 11, 0, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 19, 17, 3, 0, 0, 3, 23,
   5, 3, 0, 11, 3, 5, 0, 3, 89, 31, 3, 17, 7, 3, 11, 5, 3, 0, 0, 3, 5, 71, 3, 37, 0, 3, 7, 0, 3, 13,
   5, 3, 0, 7, 3, 5, 11, 3, 43, 13, 3, 0, 0, 3, 29, 5, 3, 7, 0, 3, 5, 0, 3, 0, 7, 3, 97, 41, 3, 0,
   5, 3, 17, 0, 3, 5, 0, 3, 7, 11, 3, 31, 0, 3, 0, 5, 3, 0, 13, 3, 5, 43, 3, 0, 59, 3, 0, 0, 3, 7,
   5, 3, 71, 0, 3, 5, 7, 3, 41, 0, 3, 0, 11, 3, 13, 5, 3, 19, 0, 3, 5, 0, 3, 11, 23, 3, 47, 7, 3, 0,
   5, 3, 0, 0, 3, 5, 19, 3, 0, 61, 3, 7, 0, 3, 37, 5, 3, 23, 7, 3, 5, 0, 3, 13, 0, 3, 11, 17, 3, 67,
   5, 3, 7, 97, 3, 5, 13, 3, 73, 7, 3, 0, 0, 3, 17]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem small_pair_divisor_check :
    ∀ i : Fin 406, let q := 9203 + 2 * i.val
      let d := smallPairDivisors[i.val]?.getD 0
      let r := partnerAbove9203 q
      (1 < d ∧ d < q ∧ d ∣ q) ∨ (1 < d ∧ d < r ∧ d ∣ r) ∨ r < q ∨
      100270433 ≤ q * r ∨ q = 9467 ∨ q = 9661 ∨ q = 9907 := by
  decide +kernel

private theorem not_bernoulli_num_dvd_of_pair_sum
    (p k residue : ℕ) [Fact p.Prime] (hk : k ≠ 0) (hkl : k + 1 < p)
    (hpos : 0 < residue) (hlt : residue < p ^ 2)
    (hs : (∑ i ∈ range p, modularPower (p ^ 2) i k) % p ^ 2 = residue) :
    ¬ (p : ℤ) ∣ (bernoulli k).num := fun hd =>
  pow_not_dvd_rangeMoment_of_modular_sum p 2 k residue hs hpos hlt
    ((prime_square_dvd_moment_iff_bernoulli_num p k hk hkl).mpr hd)

/-- A nonzero middle-prime square residue excludes the three-prime input. -/
theorem not_quartic_zero_three_primes_of_middle_sum
    (q r k residue : ℕ) (hq : q.Prime) (hr : r.Prime) (hlo : 6263 < q) (hqr : q < r)
    (hk : k = (6263 * r - 3) % (q - 1)) (hk0 : k ≠ 0) (hkl : k + 1 < q)
    (hpos : 0 < residue) (hlt : residue < q ^ 2)
    (hs : (∑ i ∈ range q, modularPower (q ^ 2) i k) % q ^ 2 = residue) :
    ¬ (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2) := by
  intro hz
  let : Fact q.Prime := ⟨hq⟩
  have hc := (quartic_zero_three_primes_at_6263_iff q r hq hr hlo hqr).mp
    (by simpa only [Nat.mul_assoc] using hz)
  have hmid := hc.2.1
  rw [← hk] at hmid
  exact not_bernoulli_num_dvd_of_pair_sum q k residue hk0 hkl hpos hlt hs hmid.2.2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The survivor class at 6263 sharpens the product bound for two
additional prime factors, including equal factors. -/
theorem quartic_zero_three_prime_product_ge_100270433 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    100270433 ≤ q * r := by
  have hfloor (p : ℕ) (hp : p.Prime) (hpn : p ∣ 6263 * (q * r)) (hne : p ≠ 6263) :
      9203 ≤ p := by
    by_contra! h
    exact hne (eq_6263_of_prime_dvd_lt_9203_of_quartic_zero _ p hn ho hp h hpn hz)
  have hqlo := hfloor q hq (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hqne
  have hrlo := hfloor r hr (dvd_mul_of_dvd_right (dvd_mul_left r q) 6263) hrne
  by_contra! h
  have hqhi : q < 10014 := by
    by_contra! hqhi
    have := (by decide : 100270433 ≤ 10014 * 10014).trans
      (Nat.mul_le_mul hqhi (hqhi.trans hqr))
    omega
  have hrhi : r < 15465 := by
    by_contra! hrhi
    have := (by decide : 100270433 ≤ 9203 * 15465).trans (Nat.mul_le_mul hqlo hrhi)
    omega
  have hc := quartic_zero_6263_class (6263 * (q * r)) hn ho (dvd_mul_right _ _) hz
  have hleft : 6263 * (q * r) ≡ q * r [MOD 6262] := by
    simpa only [one_mul] using (show 6263 ≡ 1 [MOD 6262] by decide).mul_right (q * r)
  have he := eq_partnerAbove9203 q r hrlo hrhi (hleft.symm.trans hc)
  obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega)
  let i : Fin 406 := ⟨(q - 9203) / 2, by omega⟩
  have hi : 9203 + 2 * i.val = q := by dsimp [i]; omega
  have hscreen := small_pair_divisor_check i
  simp only [hi, ← he] at hscreen
  rcases hscreen with hdiv | hdiv | horder | hprod | rfl | rfl | rfl
  · rcases (Nat.dvd_prime hq).mp hdiv.2.2 with he | he <;> omega
  · rcases (Nat.dvd_prime hr).mp hdiv.2.2 with he | he <;> omega
  · omega
  · omega
  · have hr' : r = 9649 := he.trans (by decide +kernel)
    rw [hr'] at hr hz
    have hs : (∑ i ∈ range 9467, modularPower (9467 ^ 2) i 740) % 9467 ^ 2 = 48480507 := by
      rw [show (9467 : ℕ) ^ 2 = 89624089 by decide]
      exact ModularSum89624089_740_9467.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9467 9649 740 48480507
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs hz
  · have hr' : r = 9931 := he.trans (by decide +kernel)
    rw [hr'] at hr hz
    have hs : (∑ i ∈ range 9661, modularPower (9661 ^ 2) i 6770) % 9661 ^ 2 = 37146545 := by
      rw [show (9661 : ℕ) ^ 2 = 93334921 by decide]
      exact ModularSum93334921_6770_9661.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9661 9931 6770 37146545
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs hz
  · have hr' : r = 10039 := he.trans (by decide +kernel)
    rw [hr'] at hr hz
    have hs : (∑ i ∈ range 9907, modularPower (9907 ^ 2) i 872) % 9907 ^ 2 = 14820872 := by
      rw [show (9907 : ℕ) ^ 2 = 98148649 by decide]
      exact ModularSum98148649_872_9907.residue
    exact not_quartic_zero_three_primes_of_middle_sum 9907 10039 872 14820872
      hq hr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs hz

theorem quartic_zero_three_prime_product_ge_91347083 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    91347083 ≤ q * r := by
  exact (by decide : 91347083 ≤ 100270433).trans
    (quartic_zero_three_prime_product_ge_100270433 q r hq hr hqr hqne hrne hn ho hz)

/-- Below the three-prime product floor, a composite quartic zero
divisible by 6263 must have a prime cofactor in the surviving class. -/
theorem quartic_zero_6263_has_prime_cofactor_of_pair_bound (n B : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * B) (hB : B ≤ 9203 * 9203 ^ 2)
    (hpair : ∀ q r : ℕ, q.Prime → r.Prime → q ≤ r → q ≠ 6263 → r ≠ 6263 →
      let m := 6263 * (q * r)
      7 ≤ m → Odd m → m ^ 4 ∣ (∑ i ∈ Ico 1 m, i ^ (m - 2)) → B ≤ q * r)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < B ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] := by
  have hc := quartic_zero_6263_class n hn ho hp hz
  have hsingle : ¬ 6263 ^ 2 ∣ n := fun h =>
    not_quartic_zero_of_6263_square_dvd_in_class n hn ho h hc hz
  obtain ⟨s, rfl⟩ := hp
  have hs : 1 < s := by
    by_contra! h
    obtain (rfl | rfl) : s = 0 ∨ s = 1 := by omega
    · simp at hn
    · exact hcomp (by norm_num)
  have hslt := (Nat.mul_lt_mul_left (by decide : 0 < 6263)).mp hbound
  have hsno : ¬ 6263 ∣ s := by
    intro hd
    apply hsingle
    rw [pow_two]
    exact Nat.mul_dvd_mul_left _ hd
  have hfloor (q : ℕ) (hq : q.Prime) (hqs : q ∣ s) : 9203 ≤ q := by
    by_contra! hlt
    have he := eq_6263_of_prime_dvd_lt_9203_of_quartic_zero _ q hn ho hq hlt
      (dvd_mul_of_dvd_right hqs 6263) hz
    exact hsno (he ▸ hqs)
  have hsp : s.Prime := by
    by_contra hnp
    let q := s.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqs : q ∣ s := Nat.minFac_dvd s
    obtain ⟨r, hsr⟩ := hqs
    have hr : 1 < r := by
      by_contra! h
      obtain (rfl | rfl) : r = 0 ∨ r = 1 := by omega
      · simp at hsr
        omega
      · exact hnp (by simpa [hsr] using hq)
    have hrs : r ∣ s := hsr ▸ dvd_mul_left r q
    have hqs : q ∣ s := hsr ▸ dvd_mul_right q r
    have hrp : r.Prime := by
      by_contra hnpr
      have hrf := hfloor r.minFac (Nat.minFac_prime (by omega))
        ((Nat.minFac_dvd r).trans hrs)
      have hrlo := (Nat.pow_le_pow_left hrf 2).trans (Nat.minFac_sq_le_self (by omega) hnpr)
      have hprod := Nat.mul_le_mul (hfloor q hq hqs) hrlo
      rw [← hsr] at hprod
      exact (not_lt_of_ge (hB.trans hprod)) hslt
    have hqr : q ≤ r := Nat.minFac_le_of_dvd hrp.two_le hrs
    have hqne : q ≠ 6263 := fun he => hsno (he ▸ hqs)
    have hrne : r ≠ 6263 := fun he => hsno (he ▸ hrs)
    rw [hsr] at hn ho hz hslt
    exact (not_lt_of_ge (hpair q r hq hrp
      hqr hqne hrne hn ho hz)) hslt
  have hleft : 6263 * s ≡ s [MOD 6262] := by
    simpa only [one_mul] using (show 6263 ≡ 1 [MOD 6262] by decide).mul_right s
  exact ⟨s, hsp, hfloor s hsp (dvd_refl s), hslt, rfl, hleft.symm.trans hc⟩

/-- Below the three-prime product floor, a composite quartic zero
divisible by 6263 must have a prime cofactor in the surviving class. -/
theorem quartic_zero_6263_has_prime_cofactor_lt_100270433 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 100270433)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 100270433 ∧ n = 6263 * q ∧
      q ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_has_prime_cofactor_of_pair_bound n 100270433 hn ho hcomp hp hbound
    (by decide) quartic_zero_three_prime_product_ge_100270433 hz

end OMA.A284760
