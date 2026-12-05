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

private def partnerAbove9203 (q : ℕ) : ℕ :=
  9203 + ((3289 * (q : ZMod 6262)⁻¹ - 9203 : ZMod 6262).val)

private theorem eq_partnerAbove9203 (q r : ℕ) (hlo : 9203 ≤ r) (hhi : r < 15465)
    (hclass : q * r ≡ 3289 [MOD 6262]) : r = partnerAbove9203 q := by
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
  have hdiff : ((r - 9203 : ℕ) : ZMod 6262) = 3289 * (q : ZMod 6262)⁻¹ - 9203 := by
    rw [Nat.cast_sub hlo, hr]
    norm_num
  have hv := congrArg ZMod.val hdiff
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
  unfold partnerAbove9203
  omega

private def smallPairDivisors : List ℕ :=
  [0, 2, 5, 2, 3, 2, 0, 2, 61, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 23, 2, 3, 2, 3, 2, 11, 2, 3, 2, 7,
   2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 19, 2, 3, 2, 0, 2, 47, 2, 3, 2, 59, 2,
   5, 2, 3, 2, 13, 2, 73, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 37, 2, 7, 2, 3, 2, 0, 2, 5,
   2, 3, 2, 17, 2, 71, 2, 3, 2, 5, 2, 41, 2, 3, 2, 0, 2, 67, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2,
   3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 47, 2, 5, 2, 3,
   2, 7, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 83, 2, 3, 2, 11, 2, 5, 2, 3, 2,
   41, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 23, 2, 97, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0,
   2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2,
   13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19,
   2, 3, 2, 5, 2, 53, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 37, 2, 0, 2,
   3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 89, 2, 3, 2, 7, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3,
   2, 5, 2, 0, 2, 3, 2, 0, 2, 41, 2, 3, 2, 19]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem small_pair_divisor_check :
    ∀ i : Fin 355, let q := 9203 + i.val
      let d := smallPairDivisors[i.val]?.getD 0
      let r := partnerAbove9203 q
      (1 < d ∧ d < q ∧ d ∣ q) ∨ (1 < d ∧ d < r ∧ d ∣ r) ∨ 91347083 ≤ q * r := by
  decide +kernel

private theorem no_small_prime_pair (i : Fin 355) :
    let q := 9203 + i.val
    q.Prime → (partnerAbove9203 q).Prime → 91347083 ≤ q * partnerAbove9203 q := by
  dsimp only
  intro hq hr
  rcases small_pair_divisor_check i with h | h | h
  · rcases (Nat.dvd_prime hq).mp h.2.2 with he | he <;> omega
  · rcases (Nat.dvd_prime hr).mp h.2.2 with he | he <;> omega
  · exact h

/-- The survivor class at 6263 sharpens the product bound for two
additional prime factors, including equal factors. -/
theorem quartic_zero_three_prime_product_ge_91347083 (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) (hqne : q ≠ 6263) (hrne : r ≠ 6263)
    (hn : 7 ≤ 6263 * (q * r)) (ho : Odd (6263 * (q * r)))
    (hz : (6263 * (q * r)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (q * r)), i ^ (6263 * (q * r) - 2)) :
    91347083 ≤ q * r := by
  have hfloor (p : ℕ) (hp : p.Prime) (hpn : p ∣ 6263 * (q * r)) (hne : p ≠ 6263) :
      9203 ≤ p := by
    by_contra! h
    exact hne (eq_6263_of_prime_dvd_lt_9203_of_quartic_zero _ p hn ho hp h hpn hz)
  have hqlo := hfloor q hq (dvd_mul_of_dvd_right (dvd_mul_right q r) 6263) hqne
  have hrlo := hfloor r hr (dvd_mul_of_dvd_right (dvd_mul_left r q) 6263) hrne
  by_contra! h
  have hqhi : q < 9558 := by
    by_contra! hqhi
    have := (by decide : 91347083 ≤ 9558 * 9558).trans
      (Nat.mul_le_mul hqhi (hqhi.trans hqr))
    omega
  have hrhi : r < 15465 := by
    by_contra! hrhi
    have := (by decide : 91347083 ≤ 9203 * 15465).trans (Nat.mul_le_mul hqlo hrhi)
    omega
  have hc := quartic_zero_6263_class (6263 * (q * r)) hn ho (dvd_mul_right _ _) hz
  have hleft : 6263 * (q * r) ≡ q * r [MOD 6262] := by
    simpa only [one_mul] using (show 6263 ≡ 1 [MOD 6262] by decide).mul_right (q * r)
  have he := eq_partnerAbove9203 q r hrlo hrhi (hleft.symm.trans hc)
  let i : Fin 355 := ⟨q - 9203, by omega⟩
  have hi : 9203 + i.val = q := by dsimp [i]; omega
  have hscreen := no_small_prime_pair i
  simp only [hi] at hscreen
  exact (not_lt_of_ge (hscreen hq (he ▸ hr))) (he ▸ h)

end OMA.A284760
