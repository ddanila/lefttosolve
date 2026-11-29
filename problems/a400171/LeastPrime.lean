import OMAStatements.S_oeis_a400171
import Mathlib

open OMA.S_oeis_a400171

namespace A400171

private theorem factorization_not_dvd {k p : ℕ} (hk : k ≠ 0) (hp : p ∈ k.primeFactors)
    (hpow : ¬ p ^ p ∣ k) : ¬ p ∣ k.factorization p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpdvd := Nat.dvd_of_mem_primeFactors hp
  have hpos := (hprime.dvd_iff_one_le_factorization hk).mp hpdvd
  have hlt : k.factorization p < p :=
    Nat.lt_of_not_ge fun hl => hpow ((hprime.pow_dvd_iff_le_factorization hk).mpr hl)
  exact fun hd => hlt.not_ge (Nat.le_of_dvd hpos hd)

/-- For an exponent strictly below its prime, the derivative is divisible
by that prime exactly when the input is divisible by its square. -/
theorem prime_dvd_derivative_iff_square_dvd {k p : ℕ} (hk : k ≠ 0)
    (hp : p ∈ k.primeFactors) (hpow : ¬ p ^ p ∣ k) :
    p ∣ arithmeticDerivative k ↔ p ^ 2 ∣ k := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpdvd := Nat.dvd_of_mem_primeFactors hp
  let f := fun r : ℕ => k.factorization r * (k / r)
  have hsum : p ∣ ∑ r ∈ k.primeFactors.erase p, f r := by
    apply Finset.dvd_sum
    intro r hr
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
    have hrdvd := Nat.dvd_of_mem_primeFactors hr
    have hc := (Nat.coprime_primes hprime (Nat.prime_of_mem_primeFactors hr)).mpr hne.symm
    have hprod : p ∣ (k / r) * r := by rwa [Nat.div_mul_cancel hrdvd]
    exact dvd_mul_of_dvd_right (hc.dvd_of_dvd_mul_right hprod) _
  change p ∣ ∑ r ∈ k.primeFactors, f r ↔ p ^ 2 ∣ k
  rw [← Finset.sum_erase_add _ f hp, ← Nat.dvd_add_iff_right hsum]
  change p ∣ k.factorization p * (k / p) ↔ p ^ 2 ∣ k
  rw [hprime.dvd_mul, or_iff_right (factorization_not_dvd hk hp hpow),
    Nat.dvd_div_iff_mul_dvd hpdvd, pow_two]

/-- The least prime factor, if its exponent is smaller than itself,
does not divide the primorial logarithm. -/
theorem least_prime_not_dvd_log {k p : ℕ} (hk : k ≠ 0)
    (hp : p ∈ k.primeFactors) (hmin : ∀ r ∈ k.primeFactors, p ≤ r)
    (hpow : ¬ p ^ p ∣ k) : ¬ p ∣ primorialLog k := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  let f := fun r : ℕ => k.factorization r * primorial (r - 1)
  have hsum : p ∣ ∑ r ∈ k.primeFactors.erase p, f r := by
    apply Finset.dvd_sum
    intro r hr
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
    have hle := hmin r hr
    have hpd : p ∣ primorial (r - 1) := hprime.dvd_primorial_iff.mpr (by omega)
    exact dvd_mul_of_dvd_right hpd _
  change ¬ p ∣ ∑ r ∈ k.primeFactors, f r
  rw [← Finset.sum_erase_add _ f hp, ← Nat.dvd_add_iff_right hsum]
  change ¬ p ∣ k.factorization p * primorial (p - 1)
  rw [hprime.dvd_mul, or_iff_right (factorization_not_dvd hk hp hpow),
    hprime.dvd_primorial_iff]
  have := hprime.pos
  omega

/-- At the least prime factor, the divisibility test passes to the quotient. -/
theorem least_prime_dvd_quotient_iff_square_dvd {k p : ℕ} (hk : k ≠ 0)
    (hp : p ∈ k.primeFactors) (hmin : ∀ r ∈ k.primeFactors, p ≤ r)
    (hpow : ¬ p ^ p ∣ k) (hdvd : primorialLog k ∣ arithmeticDerivative k) :
    p ∣ arithmeticDerivative k / primorialLog k ↔ p ^ 2 ∣ k := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hlog := least_prime_not_dvd_log hk hp hmin hpow
  have he := Nat.div_mul_cancel hdvd
  have hd : p ∣ arithmeticDerivative k ↔ p ∣ arithmeticDerivative k / primorialLog k := by
    nth_rw 1 [← he]
    rw [hp'.dvd_mul, or_iff_left hlog]
  exact hd.symm.trans (prime_dvd_derivative_iff_square_dvd hk hp hpow)

/-- A quotient of one forces the least prime exponent to be one. -/
theorem quotient_one_least_prime_exponent {k p : ℕ} (hk : k ≠ 0)
    (hp : p ∈ k.primeFactors) (hmin : ∀ r ∈ k.primeFactors, p ≤ r)
    (hpow : ¬ p ^ p ∣ k) (hdvd : primorialLog k ∣ arithmeticDerivative k)
    (hq : arithmeticDerivative k / primorialLog k = 1) : k.factorization p = 1 := by
  have hsq : ¬ p ^ 2 ∣ k := by
    rw [← least_prime_dvd_quotient_iff_square_dvd hk hp hmin hpow hdvd, hq]
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp₁ := (hprime.dvd_iff_one_le_factorization hk).mp (Nat.dvd_of_mem_primeFactors hp)
  have hp₂ : ¬ 2 ≤ k.factorization p := by
    rwa [← hprime.pow_dvd_iff_le_factorization hk]
  omega

/-- The exact quotient criterion holds on all positive prime powers. -/
theorem target_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hpow : ¬ p ^ p ∣ p ^ e)
    (hdvd : primorialLog (p ^ e) ∣ arithmeticDerivative (p ^ e)) :
    (arithmeticDerivative (p ^ e) / primorialLog (p ^ e) = 1 ↔ Squarefree (p ^ e)) := by
  have hf : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow he.ne' hp
  have hm : p ∈ (p ^ e).primeFactors := by simp [hf]
  have hmin : ∀ r ∈ (p ^ e).primeFactors, p ≤ r := by simp [hf]
  constructor
  · intro hq
    have heq := quotient_one_least_prime_exponent (pow_ne_zero e hp.ne_zero) hm hmin hpow hdvd hq
    rw [Nat.factorization_pow_self hp] at heq
    simpa [heq] using hp.squarefree
  · intro hs
    have heq : e = 1 := Nat.squarefree_pow_iff hp.ne_one he.ne' |>.mp hs |>.2
    subst e
    simp only [pow_one] at hdvd ⊢
    have hderiv : arithmeticDerivative p = 1 := by
      simp [arithmeticDerivative, hp, Nat.div_self hp.pos]
    have hlog : primorialLog p = 1 := Nat.dvd_one.mp (hderiv ▸ hdvd)
    simp [hderiv, hlog]

end A400171
