import QuarticPairing

namespace OMA.A284760

/-- At the least prime factor of an aligned divisor, the coprime
factor of the alignment modulus cannot cancel against the divisor. -/
theorem aligned_cofactor_minFac_dvd (d s : ℕ) (hd : 1 < d) (hs : 1 ≤ s)
    (halign : alignedCofactorModulus d ∣ s - 1) :
    d.minFac ^ (d.factorization d.minFac - 1) * (d.minFac - 1) ∣ s - 1 := by
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ d := Nat.minFac_dvd d
  have hcop : (p - 1).Coprime d := by
    apply Nat.coprime_of_dvd
    intro q hq hqpred hqd
    have hmin : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqd
    have hq2 := hq.two_le
    have hle : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqpred
    omega
  have ha := (aligned_cofactor_iff d s (by omega) hs).mpr halign p hp hpd
  have h := (prime_cofactor_alignment_iff d s p (by omega) hs hp hpd).mp ha
  simpa only [hcop.gcd_eq_one, Nat.div_one] using h

/-- An aligned proper divisor requires a cofactor at least one more
than the part of its alignment modulus forced by its least prime. -/
theorem aligned_cofactor_minFac_lower_bound (d s : ℕ) (hd : 1 < d) (hs : 1 < s)
    (halign : alignedCofactorModulus d ∣ s - 1) :
    d.minFac ^ (d.factorization d.minFac - 1) * (d.minFac - 1) + 1 ≤ s := by
  have h := Nat.le_of_dvd (by omega : 0 < s - 1)
    (aligned_cofactor_minFac_dvd d s hd (by omega) halign)
  omega

/-- An aligned two-prime divisor has an explicit divisibility test
at each of its prime factors. -/
theorem aligned_two_prime_cofactor_iff (p q s : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hs : 1 ≤ s) :
    alignedCofactorModulus (p * q) ∣ s - 1 ↔
      (p - 1) ∣ s - 1 ∧ (q - 1) / (q - 1).gcd p ∣ s - 1 := by
  have hd : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have hsq := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq))).mpr
    ⟨hp.squarefree, hq.squarefree⟩
  have hfac (r : ℕ) (hr : r.Prime) (hrd : r ∣ p * q) : (p * q).factorization r = 1 := by
    have hpos := hr.factorization_pos_of_dvd hd hrd
    have hle := (Nat.squarefree_iff_factorization_le_one hd).mp hsq r
    omega
  have hcop (r : ℕ) (hr : r.Prime) : (r - 1).Coprime r :=
    ((Nat.coprime_self_sub_right hr.one_le).mpr (Nat.coprime_one_right r)).symm
  have hpg : (p - 1).gcd (p * q) = 1 := by
    have hc : (p - 1).Coprime q := (hq.coprime_iff_not_dvd.mpr fun h =>
      (by omega : ¬ q ≤ p - 1) (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h)).symm
    exact ((hcop p hp).mul_right hc).gcd_eq_one
  have hqg : (q - 1).gcd (p * q) = (q - 1).gcd p := by
    rw [Nat.mul_comm p q]
    exact Nat.gcd_mul_right_right_of_gcd_eq_one (hcop q hq)
  have hpd : p ∣ p * q := dvd_mul_right p q
  have hqd : q ∣ p * q := dvd_mul_left q p
  have hpiff := prime_cofactor_alignment_iff (p * q) s p hd hs hp hpd
  have hqiff := prime_cofactor_alignment_iff (p * q) s q hd hs hq hqd
  simp only [hfac p hp hpd, Nat.sub_self, pow_zero, one_mul, hpg, Nat.div_one] at hpiff
  simp only [hfac q hq hqd, Nat.sub_self, pow_zero, one_mul, hqg] at hqiff
  rw [← aligned_cofactor_iff (p * q) s hd hs]
  constructor
  · intro h
    exact ⟨hpiff.mp (by simpa only [hfac p hp hpd] using h p hp hpd),
      hqiff.mp (by simpa only [hfac q hq hqd] using h q hq hqd)⟩
  · rintro ⟨h₁, h₂⟩ r hr hrd
    rcases hr.dvd_mul.mp hrd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
      simpa only [hfac r hr (dvd_mul_right r q)] using hpiff.mpr h₁
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
      simpa only [hfac r hr (dvd_mul_left r p)] using hqiff.mpr h₂

/-- If the cofactor is smaller than the largest prime of an aligned
two-prime divisor, the smaller prime must divide the larger minus one. -/
theorem aligned_two_prime_small_cofactor (p q s : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hs : 1 < s) (hsq : s < q)
    (halign : alignedCofactorModulus (p * q) ∣ s - 1) :
    p ∣ q - 1 ∧ q ≤ p * (s - 1) + 1 := by
  have h := ((aligned_two_prime_cofactor_iff p q s hp hq hpq (by omega)).mp halign).2
  have hpd : p ∣ q - 1 := by
    by_contra! hnd
    have hg : (q - 1).gcd p = 1 := (hp.coprime_iff_not_dvd.mpr hnd).symm.gcd_eq_one
    rw [hg, Nat.div_one] at h
    have hle := Nat.le_of_dvd (by omega : 0 < s - 1) h
    omega
  have hg : (q - 1).gcd p = p := Nat.gcd_eq_right hpd
  rw [hg] at h
  have hle := Nat.le_of_dvd (by omega : 0 < s - 1) h
  have hh := Nat.mul_le_mul_right p hle
  rw [Nat.div_mul_cancel hpd, Nat.mul_comm (s - 1)] at hh
  exact ⟨hpd, by omega⟩

/-- If the largest of three distinct primes exceeds the product of
the other two, an aligned proper divisor must lie in that product. -/
theorem three_prime_dominant_factor_alignment_iff (p q r : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hprod : p * q < r) :
    (∃ d : ℕ, 1 < d ∧ d ∣ p * q * r ∧ d < p * q * r ∧
      (∀ a : ℕ, a.Prime → a ∣ d →
        p * q * r ≡ d [MOD (a ^ (2 * d.factorization a)).totient])) ↔
      alignedCofactorModulus p ∣ q * r - 1 ∨ alignedCofactorModulus q ∣ p * r - 1 ∨
        alignedCofactorModulus (p * q) ∣ r - 1 := by
  have hpq1 : 1 < p * q := one_lt_mul'' hp.one_lt hq.one_lt
  have hnr : ¬ alignedCofactorModulus r ∣ p * q - 1 := by
    intro h
    have hh := aligned_cofactor_minFac_lower_bound r (p * q) hr.one_lt hpq1 h
    rw [hr.minFac_eq, hr.factorization_self, Nat.sub_self, pow_zero, one_mul] at hh
    omega
  have hnpr : ¬ alignedCofactorModulus (p * r) ∣ q - 1 := by
    intro h
    have hh := (aligned_two_prime_small_cofactor p r q hp hr (hpq.trans hqr)
      hq.one_lt hqr h).2
    have hp2 := hp.two_le
    have hmul : p * q = p * (q - 1) + p := by
      conv_lhs => rw [← Nat.sub_add_cancel hq.one_le]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hnqr := three_prime_top_pair_not_aligned p q r hp hq hr hpq hqr
  rw [three_prime_aligned_divisor_iff p q r hp hq hr]
  simp only [hnr, hnpr, hnqr, false_or, or_false]

end OMA.A284760
