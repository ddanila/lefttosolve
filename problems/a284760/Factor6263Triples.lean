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

end OMA.A284760
