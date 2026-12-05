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

end OMA.A284760
