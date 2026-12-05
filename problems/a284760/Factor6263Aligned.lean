import AlignedQuarticTransfer
import AlignmentBounds
import Factor6263TwoMillion
import Prime6263Direct

namespace OMA.A284760

open Finset

/-- An aligned squarefree pair containing 6263 inherits the
semiprime residue and Bernoulli divisor conditions, as well as the
existing certified lower bound on its second prime. -/
theorem aligned_pair_6263_constraints (n q : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hq : q.Prime) (hpq : 6263 < q)
    (hqdn : 6263 * q ∣ n)
    (ha : ∀ p : ℕ, p.Prime → p ∣ 6263 * q →
      n ≡ 6263 * q [MOD (p ^ (2 * (6263 * q).factorization p)).totient])
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    q ≡ 3289 [MOD 6262] ∧ (q : ℤ) ∣ (bernoulli 6260).num ∧ 2508089 ≤ q := by
  have hp : Nat.Prime 6263 := by norm_num
  have hd7 : 7 ≤ 6263 * q :=
    (by decide : 7 ≤ 6263 * 1).trans (Nat.mul_le_mul_left _ hq.one_le)
  have hs : Squarefree (6263 * q) :=
    (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hpq.ne)).mpr ⟨hp.squarefree, hq.squarefree⟩
  have hod := ho.of_dvd_nat hqdn
  have hz := quartic_zero_of_aligned_squarefree_dvd n (6263 * q) hn ho hd7 hqdn hs ha hd
  have hc := quartic_zero_6263_class (6263 * q) hd7 hod (dvd_mul_right _ _) hz
  have hl : 6263 * q ≡ q [MOD 6262] := by
    simpa only [one_mul] using (show 6263 ≡ 1 [MOD 6262] by decide).mul_right q
  refine ⟨hl.symm.trans hc,
    semiprime_bernoulli_num_dvd_of_quartic_zero 6263 q hp hq hpq (by decide) hz, ?_⟩
  by_contra! h
  have hcomp : ¬ (6263 * q).Prime := by
    intro ht
    rcases (Nat.dvd_prime ht).mp (dvd_mul_right 6263 q) with h1 | h2
    · omega
    · have hlt : 6263 < 6263 * q := by
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt (by decide : 0 < 6263)
      omega
  exact not_quartic_zero_of_composite_with_6263_lt_2508089_mul (6263 * q) hd7 hod hcomp
    (dvd_mul_right _ _) (Nat.mul_lt_mul_of_pos_left h (by decide)) hz

/-- Below the certified pair bound, only the two larger singleton
divisors can be aligned at a quartic zero of the form 6263*q*r. -/
theorem aligned_three_prime_divisor_at_6263_iff_of_lt (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hpq : 6263 < q) (hqr : q < r) (hrb : r < 2508089)
    (hd : (6263 * q * r) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * q * r), i ^ (6263 * q * r - 2)) :
    (∃ d : ℕ, 1 < d ∧ d ∣ 6263 * q * r ∧ d < 6263 * q * r ∧
      (∀ a : ℕ, a.Prime → a ∣ d →
        6263 * q * r ≡ d [MOD (a ^ (2 * d.factorization a)).totient])) ↔
      alignedCofactorModulus q ∣ 6263 * r - 1 ∨ alignedCofactorModulus r ∣ 6263 * q - 1 := by
  let n := 6263 * q * r
  have hp : Nat.Prime 6263 := by norm_num
  have hn : 7 ≤ n :=
    (by decide : 7 ≤ 6263 * 1 * 1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq.one_le) hr.one_le)
  have ho : Odd n := ((show Odd 6263 by decide).mul (hq.odd_of_ne_two (by omega))).mul
    (hr.odd_of_ne_two (by omega))
  have hpd : 6263 ∣ n := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hc := quartic_zero_6263_class n hn ho hpd hd
  have hpno : ¬ alignedCofactorModulus 6263 ∣ q * r - 1 := by
    intro h
    have hprod : 1 ≤ q * r := by simpa using Nat.mul_le_mul hq.one_le hr.one_le
    have ha := (aligned_cofactor_iff 6263 (q * r) (by decide) hprod).mpr h
    rw [← Nat.mul_assoc] at ha
    have hm := (squarefree_alignment_iff n 6263 (by decide) hp.squarefree hpd).mp ha 6263 hp (dvd_refl _)
    have hbad : 6263 ≡ 3289 [MOD 6262] := hm.symm.trans hc
    exact (by decide : ¬ 6263 ≡ 3289 [MOD 6262]) hbad
  have hpair (s t : ℕ) (hs : s.Prime) (ht : t.Prime) (hp_lt : 6263 < s)
      (hsb : s < 2508089) (he : n = 6263 * s * t) :
      ¬ alignedCofactorModulus (6263 * s) ∣ t - 1 := by
    intro ha
    have hdn : 6263 * s ∣ n := he ▸ dvd_mul_right _ _
    have h := (aligned_cofactor_iff (6263 * s) t (by positivity) ht.one_le).mpr ha
    have hboth := aligned_pair_6263_constraints n s hn ho hs hp_lt hdn (he ▸ h) hd
    exact (not_le_of_gt hsb) hboth.2.2
  rw [three_prime_aligned_divisor_iff 6263 q r hp hq hr]
  simp only [hpno, hpair q r hq hr hpq (hqr.trans hrb) rfl,
    hpair r q hr hq (hpq.trans hqr) hrb (by dsimp [n]; ac_rfl),
    three_prime_top_pair_not_aligned 6263 q r hp hq hr hpq hqr, false_or, or_false]

/-- If the pair 6263*r is aligned in a three-prime quartic zero,
the two larger primes lie on one of two explicit affine families. -/
theorem aligned_larger_pair_6263_iff (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hpq : 6263 < q) (hqr : q < r)
    (hd : (6263 * q * r) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * q * r), i ^ (6263 * q * r - 2)) :
    alignedCofactorModulus (6263 * r) ∣ q - 1 ↔
      ∃ t : ℕ, t ≡ 3288 [MOD 6262] ∧ r = 6263 * t + 1 ∧
        (q = 3131 * t + 1 ∨ q = 6262 * t + 1) := by
  have hp : Nat.Prime 6263 := by norm_num
  have hpr := hpq.trans hqr
  have ha := aligned_two_prime_cofactor_iff 6263 r q hp hr hpr hq.one_le
  constructor
  · intro h
    obtain ⟨hqdiv, htdiv⟩ := ha.mp h
    obtain ⟨hrdiv, _⟩ := aligned_two_prime_small_cofactor 6263 r q hp hr hpr hq.one_lt hqr h
    obtain ⟨t, ht⟩ := hrdiv
    have hrform : r = 6263 * t + 1 := by omega
    have htpos : 0 < t := by omega
    have hq1 : q ≡ 1 [MOD 6262] :=
      ((Nat.modEq_iff_dvd' hq.one_le).mpr hqdiv).symm
    have hn : 7 ≤ 6263 * q * r :=
      (by decide : 7 ≤ 6263 * 1 * 1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq.one_le) hr.one_le)
    have ho := ((show Odd 6263 by decide).mul (hq.odd_of_ne_two (by omega))).mul
      (hr.odd_of_ne_two (by omega))
    have hc := quartic_zero_6263_class (6263 * q * r) hn ho
      ((dvd_mul_right _ _).trans (dvd_mul_right _ _)) hd
    have hleft : 6263 * q * r ≡ r [MOD 6262] := by
      simpa only [one_mul] using
        ((show 6263 ≡ 1 [MOD 6262] by decide).mul hq1).mul_right r
    have hrclass := hleft.symm.trans hc
    have hrt : r ≡ t + 1 [MOD 6262] := by
      rw [hrform]
      simpa only [one_mul] using
        ((show 6263 ≡ 1 [MOD 6262] by decide).mul_right t).add_right 1
    have htclass : t ≡ 3288 [MOD 6262] := by
      exact Nat.ModEq.add_right_cancel' 1 (hrt.symm.trans hrclass)
    have hcop : t.Coprime 3131 :=
      ((htclass.of_dvd (by decide : 3131 ∣ 6262)).gcd_eq).trans (by decide)
    have hg : (r - 1).gcd 6263 = 6263 := Nat.gcd_eq_right ⟨t, ht⟩
    rw [hg, ht, Nat.mul_div_cancel_left _ (by decide : 0 < 6263)] at htdiv
    have hqmul : t * 3131 ∣ q - 1 :=
      hcop.mul_dvd_of_dvd_of_dvd htdiv ((by decide : 3131 ∣ 6262).trans hqdiv)
    obtain ⟨b, hb⟩ := hqmul
    have hb0 : b ≠ 0 := by
      intro hz
      simp only [hz, mul_zero] at hb
      omega
    have hb2 : b ≤ 2 := by
      by_contra! hbig
      have hh := Nat.mul_le_mul_left (t * 3131) (show 3 ≤ b by omega)
      have hh' : 9393 * t ≤ q - 1 := by
        rw [hb]
        simpa only [show t * 3131 * 3 = 9393 * t by ring] using hh
      omega
    refine ⟨t, htclass, hrform, ?_⟩
    have hcases : b = 1 ∨ b = 2 := by omega
    rcases hcases with rfl | rfl
    · simp only [mul_one] at hb
      omega
    · rw [mul_assoc] at hb
      omega
  · rintro ⟨t, htclass, rfl, hqform⟩
    have hte : 2 ∣ t := Nat.modEq_zero_iff_dvd.mp
      ((htclass.of_dvd (by decide : 2 ∣ 6262)).trans (by decide : 3288 ≡ 0 [MOD 2]))
    have hqdiv : 6262 ∣ q - 1 := by
      rcases hqform with rfl | rfl
      · obtain ⟨s, rfl⟩ := hte
        rw [Nat.add_sub_cancel, ← mul_assoc]
        exact dvd_mul_right _ _
      · rw [Nat.add_sub_cancel]
        exact dvd_mul_right _ _
    have hg : (6263 * t + 1 - 1).gcd 6263 = 6263 := by
      rw [Nat.add_sub_cancel, Nat.gcd_eq_right (dvd_mul_right _ _)]
    refine ha.mpr ⟨hqdiv, ?_⟩
    rw [hg, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 6263)]
    rcases hqform with rfl | rfl <;> rw [Nat.add_sub_cancel] <;> exact dvd_mul_left _ _


private def largerPairDivisorWitnesses : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 41, 43, 47, 83, 97, 139, 1061}

private theorem first_larger_pair_rows_have_composite (j : Fin 42) (b : Fin 2) :
    let t := 3288 + 6262 * j.val
    let q := 3131 * (b.val + 1) * t + 1
    let r := 6263 * t + 1
    ∃ d ∈ largerPairDivisorWitnesses, 1 < d ∧ (d < q ∧ d ∣ q ∨ d < r ∧ d ∣ r) := by
  revert j b
  decide +kernel

/-- Neither family for the larger aligned pair contains two primes
below 1667786797 at the larger factor. -/
theorem aligned_larger_pair_6263_lower_bound (q r : ℕ)
    (hq : q.Prime) (hr : r.Prime) (hpq : 6263 < q) (hqr : q < r)
    (hd : (6263 * q * r) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * q * r), i ^ (6263 * q * r - 2))
    (ha : alignedCofactorModulus (6263 * r) ∣ q - 1) :
    1667786797 ≤ r := by
  obtain ⟨t, hclass, hrform, hqform⟩ := (aligned_larger_pair_6263_iff q r hq hr hpq hqr hd).mp ha
  have htmod : t % 6262 = 3288 := hclass
  let j := t / 6262
  have htrepr : 3288 + 6262 * j = t := by
    rw [← htmod]
    exact Nat.mod_add_div _ _
  by_contra! hsmall
  have hj : j < 42 := by omega
  have hbad (b : Fin 2) (he : 3131 * (b.val + 1) * t + 1 = q) : False := by
    have h := first_larger_pair_rows_have_composite ⟨j, hj⟩ b
    change ∃ d ∈ largerPairDivisorWitnesses, 1 < d ∧
      (d < 3131 * (b.val + 1) * (3288 + 6262 * j) + 1 ∧ d ∣ 3131 * (b.val + 1) * (3288 + 6262 * j) + 1 ∨
        d < 6263 * (3288 + 6262 * j) + 1 ∧ d ∣ 6263 * (3288 + 6262 * j) + 1) at h
    rw [htrepr, he, ← hrform] at h
    obtain ⟨d, _, hd1, hh | hh⟩ := h
    · rcases (Nat.dvd_prime hq).mp hh.2 with he | he <;> omega
    · rcases (Nat.dvd_prime hr).mp hh.2 with he | he <;> omega
  rcases hqform with hqform | hqform
  · exact hbad 0 (by simpa using hqform.symm)
  · exact hbad 1 (by simpa using hqform.symm)


end OMA.A284760
