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

private theorem power_dvd_derivative_bounded {k p j : ℕ} (hk : k ≠ 0)
    (hp : p ∈ k.primeFactors) (hpow : ¬ p ^ p ∣ k) (hj : j ≤ k.factorization p) :
    p ^ j ∣ arithmeticDerivative k ↔ j < k.factorization p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpdvd := Nat.dvd_of_mem_primeFactors hp
  have hpk : p ^ j ∣ k := (hprime.pow_dvd_iff_le_factorization hk).mpr hj
  let f := fun r : ℕ => k.factorization r * (k / r)
  have hsum : p ^ j ∣ ∑ r ∈ k.primeFactors.erase p, f r := by
    apply Finset.dvd_sum
    intro r hr
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
    have hrdvd := Nat.dvd_of_mem_primeFactors hr
    have hc := (Nat.coprime_primes hprime (Nat.prime_of_mem_primeFactors hr)).mpr hne.symm
    have hprod : p ^ j ∣ (k / r) * r := by rwa [Nat.div_mul_cancel hrdvd]
    exact dvd_mul_of_dvd_right ((hc.pow_left j).dvd_of_dvd_mul_right hprod) _
  change p ^ j ∣ ∑ r ∈ k.primeFactors, f r ↔ j < k.factorization p
  rw [← Finset.sum_erase_add _ f hp, ← Nat.dvd_add_iff_right hsum]
  change p ^ j ∣ k.factorization p * (k / p) ↔ j < k.factorization p
  have hc : (p ^ j).Coprime (k.factorization p) :=
    (hprime.coprime_pow_of_not_dvd (factorization_not_dvd hk hp hpow)).symm
  have hcancel : p ^ j ∣ k.factorization p * (k / p) ↔ p ^ j ∣ k / p :=
    ⟨hc.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  rw [hcancel, Nat.dvd_div_iff_mul_dvd hpdvd, mul_comm p, ← pow_succ,
    hprime.pow_dvd_iff_le_factorization hk]
  omega

/-- Each prime factor with exponent below itself loses exactly one exponent
under arithmetic differentiation. -/
theorem derivative_factorization_of_small_exponent {k p : ℕ} (hk : k ≠ 0)
    (hp : p ∈ k.primeFactors) (hpow : ¬ p ^ p ∣ k) :
    (arithmeticDerivative k).factorization p = k.factorization p - 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := (hprime.dvd_iff_one_le_factorization hk).mp (Nat.dvd_of_mem_primeFactors hp)
  have hnot : ¬ p ^ k.factorization p ∣ arithmeticDerivative k := by
    rw [power_dvd_derivative_bounded hk hp hpow le_rfl]
    exact lt_irrefl _
  have hn : arithmeticDerivative k ≠ 0 := fun he => hnot (he.symm ▸ dvd_zero _)
  have hlow : p ^ (k.factorization p - 1) ∣ arithmeticDerivative k :=
    (power_dvd_derivative_bounded hk hp hpow (by omega)).mpr (by omega)
  rw [hprime.pow_dvd_iff_le_factorization hn] at hnot hlow
  omega

/-- For an exponent strictly below its prime, the derivative is divisible
by that prime exactly when the input is divisible by its square. -/
theorem prime_dvd_derivative_iff_square_dvd {k p : ℕ} (hk : k ≠ 0)
    (hp : p ∈ k.primeFactors) (hpow : ¬ p ^ p ∣ k) :
    p ∣ arithmeticDerivative k ↔ p ^ 2 ∣ k := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := (hprime.dvd_iff_one_le_factorization hk).mp (Nat.dvd_of_mem_primeFactors hp)
  simpa [pow_one, hprime.pow_dvd_iff_le_factorization hk,
    show 1 < k.factorization p ↔ 2 ≤ k.factorization p by omega] using
    (power_dvd_derivative_bounded hk hp hpow hpos)

/-- On the entire admissible domain, squarefreeness is equivalent to
coprimality of the input and its arithmetic derivative. -/
theorem squarefree_iff_coprime_derivative {k : ℕ} (hk : k ≠ 0)
    (hpow : ∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) :
    Squarefree k ↔ k.Coprime (arithmeticDerivative k) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro hs
    by_contra hn
    obtain ⟨p, hp, hpk, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hm := Nat.mem_primeFactors.mpr ⟨hp, hpk, hk⟩
    have hd := (prime_dvd_derivative_iff_square_dvd hk hm (hpow p hp)).mp hpd
    exact hs p hp (by simpa only [pow_two] using hd)
  · intro hc p hp hs
    have hpk : p ∣ k := (dvd_mul_right p p).trans hs
    have hm := Nat.mem_primeFactors.mpr ⟨hp, hpk, hk⟩
    have hpd := (prime_dvd_derivative_iff_square_dvd hk hm (hpow p hp)).mpr
      (by simpa only [pow_two] using hs)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpk, hpd⟩) hc

/-- Squarefreeness is equivalent to coprimality with both factors
of the arithmetic derivative in the platform premise. -/
theorem squarefree_iff_coprime_quotient_and_log {k : ℕ} (hk : k ≠ 0)
    (hpow : ∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k)
    (hdvd : primorialLog k ∣ arithmeticDerivative k) :
    Squarefree k ↔ k.Coprime (arithmeticDerivative k / primorialLog k) ∧
      k.Coprime (primorialLog k) := by
  calc
    Squarefree k ↔ k.Coprime (arithmeticDerivative k) :=
      squarefree_iff_coprime_derivative hk hpow
    _ ↔ k.Coprime (arithmeticDerivative k / primorialLog k * primorialLog k) :=
      iff_of_eq (congrArg (k.Coprime ·) (Nat.div_mul_cancel hdvd).symm)
    _ ↔ _ := Nat.coprime_mul_iff_right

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

/-- Under exact divisibility, the logarithm and quotient split the
derivative's prime exponent at every prime dividing the input. -/
theorem quotient_factorization_add_log {k p : ℕ} (hk : k ≠ 0)
    (hp : p ∈ k.primeFactors) (hpow : ¬ p ^ p ∣ k)
    (hdvd : primorialLog k ∣ arithmeticDerivative k) :
    (arithmeticDerivative k / primorialLog k).factorization p +
      (primorialLog k).factorization p = k.factorization p - 1 := by
  have hnot : ¬ p ^ k.factorization p ∣ arithmeticDerivative k := by
    rw [power_dvd_derivative_bounded hk hp hpow le_rfl]
    exact lt_irrefl _
  have hn : arithmeticDerivative k ≠ 0 := fun he => hnot (he.symm ▸ dvd_zero _)
  have he := Nat.div_mul_cancel hdvd
  have hprod : arithmeticDerivative k / primorialLog k * primorialLog k ≠ 0 :=
    he.symm ▸ hn
  have hs := congrArg (fun n : ℕ => n.factorization p) he
  rw [Nat.factorization_mul (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod),
    Finsupp.add_apply, derivative_factorization_of_small_exponent hk hp hpow] at hs
  exact hs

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

private theorem twice_lt_primorial_before_prime {r : ℕ} (hr : r.Prime) (hr₇ : 7 ≤ r) :
    2 * r < primorial (r - 1) := by
  by_cases hsmall : r ≤ 12
  · have hp : 30 ≤ primorial (r - 1) := by
      have hm := primorial_mono (show 6 ≤ r - 1 by omega)
      rwa [show primorial 6 = 30 by decide] at hm
    omega
  · have hpos : r / 2 ≠ 0 := by omega
    obtain ⟨q, hq, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (r / 2) hpos
    have hr_odd : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    have hq_dvd : q ∣ primorial (r - 1) := hq.dvd_primorial_iff.mpr (by omega)
    have h6 : 6 ∣ primorial (r - 1) := by
      have hd := primorial_dvd_primorial (show 3 ≤ r - 1 by omega)
      rwa [show primorial 3 = 6 by decide] at hd
    have hcop := Nat.coprime_of_lt_prime (n := 6) (by decide) (by omega) hq
    have hprod := Nat.le_of_dvd (primorial_pos (r - 1)) (hcop.mul_dvd_of_dvd_of_dvd hq_dvd h6)
    omega

private theorem semiprime_formulas {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hlt : p < r) :
    arithmeticDerivative (p * r) = p + r ∧
      primorialLog (p * r) = primorial (p - 1) + primorial (r - 1) := by
  have hf : (p * r).primeFactors = {p, r} := by
    simp [Nat.primeFactors_mul hp.ne_zero hr.ne_zero, hp, hr]
  have hfp : (p * r).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hr.ne_zero, Finsupp.add_apply,
      hp.factorization_self]
    have hz : r.factorization p = 0 := by
      simp [hr.factorization, hlt.ne]
    rw [hz, add_zero]
  have hfr : (p * r).factorization r = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hr.ne_zero, Finsupp.add_apply,
      hr.factorization_self]
    have hz : p.factorization r = 0 := by
      simp [hp.factorization, hlt.ne.symm]
    rw [hz, zero_add]
  constructor
  · unfold arithmeticDerivative
    rw [hf, Finset.sum_pair hlt.ne, hfp, hfr, one_mul, one_mul,
      Nat.mul_comm p r, Nat.mul_div_cancel _ hp.pos,
      Nat.mul_comm r p, Nat.mul_div_cancel _ hr.pos, add_comm]
  · unfold primorialLog
    rw [hf, Finset.sum_pair hlt.ne, hfp, hfr, one_mul, one_mul]

private theorem formulas_ten : arithmeticDerivative 10 = 7 ∧ primorialLog 10 = 7 := by
  have h := semiprime_formulas (p := 2) (r := 5) (by decide) (by decide) (by decide)
  simpa [show primorial 4 = 6 by decide] using h

private theorem formulas_fifteen : arithmeticDerivative 15 = 8 ∧ primorialLog 15 = 8 := by
  have h := semiprime_formulas (p := 3) (r := 5) (by decide) (by decide) (by decide)
  simpa [show primorial 4 = 6 by decide] using h

/-- Among products of two distinct primes, only 10 and 15 satisfy
the exact divisibility premise. -/
theorem semiprime_divisibility_classification {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hlt : p < r) :
    primorialLog (p * r) ∣ arithmeticDerivative (p * r) ↔ p * r = 10 ∨ p * r = 15 := by
  constructor
  · intro hd
    have hf := semiprime_formulas hp hr hlt
    rw [hf.1, hf.2] at hd
    have hle := Nat.le_of_dvd (Nat.add_pos_left hp.pos r) hd
    have hr₆ : r ≤ 6 := by
      by_contra! hbig
      have := twice_lt_primorial_before_prime hr hbig
      omega
    have hp₂ := hp.two_le
    have hr₂ := hr.two_le
    interval_cases r <;> interval_cases p <;> try contradiction
    all_goals decide
  · rintro (h | h)
    · rw [h, formulas_ten.1, formulas_ten.2]
    · rw [h, formulas_fifteen.1, formulas_fifteen.2]

/-- The conjectured quotient is one throughout the squarefree semiprime domain. -/
theorem semiprime_integral_quotient_one {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hlt : p < r) (hd : primorialLog (p * r) ∣ arithmeticDerivative (p * r)) :
    arithmeticDerivative (p * r) / primorialLog (p * r) = 1 := by
  rcases (semiprime_divisibility_classification hp hr hlt).mp hd with h | h
  · rw [h, formulas_ten.1, formulas_ten.2]
  · rw [h, formulas_fifteen.1, formulas_fifteen.2]

/-- For squarefree inputs with one or two prime factors, the only inputs
with integral quotients are 2, 10 and 15. Each quotient is one. -/
theorem squarefree_small_support {k : ℕ} (hk : 1 < k) (hs : Squarefree k)
    (hcard : k.primeFactors.card ≤ 2) :
    primorialLog k ∣ arithmeticDerivative k →
      (k = 2 ∨ k = 10 ∨ k = 15) ∧ arithmeticDerivative k / primorialLog k = 1 := by
  intro hd
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hcard₁ : 1 ≤ k.primeFactors.card := by
    by_contra! h
    have hempty := Finset.card_eq_zero.mp (show k.primeFactors.card = 0 by omega)
    rw [hempty, Finset.prod_empty] at hprod
    omega
  rcases show k.primeFactors.card = 1 ∨ k.primeFactors.card = 2 by omega with h₁ | h₂
  · obtain ⟨p, hsingle⟩ := Finset.card_eq_one.mp h₁
    have hp := Nat.prime_of_mem_primeFactors (show p ∈ k.primeFactors by simp [hsingle])
    rw [hsingle, Finset.prod_singleton] at hprod
    subst k
    have hd₁ : arithmeticDerivative p = 1 := by
      simp [arithmeticDerivative, hp, Nat.div_self hp.pos]
    have hlog : primorialLog p = 1 := Nat.dvd_one.mp (hd₁ ▸ hd)
    have hp₂ : p = 2 := by
      by_contra! hne
      have hle := primorial_mono (show 2 ≤ p - 1 by have := hp.two_le; omega)
      simp [primorialLog, hp] at hlog
      simp only [primorial_two] at hle
      omega
    exact ⟨Or.inl hp₂, by simp [hd₁, hlog]⟩
  · obtain ⟨p, r, hne, hpair⟩ := Finset.card_eq_two.mp h₂
    have hp := Nat.prime_of_mem_primeFactors (show p ∈ k.primeFactors by simp [hpair])
    have hr := Nat.prime_of_mem_primeFactors (show r ∈ k.primeFactors by simp [hpair])
    rw [hpair, Finset.prod_pair hne] at hprod
    have order_case {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b)
        (h : a * b = k) : (k = 2 ∨ k = 10 ∨ k = 15) ∧
          arithmeticDerivative k / primorialLog k = 1 := by
      rw [← h] at hd ⊢
      exact ⟨Or.inr ((semiprime_divisibility_classification ha hb hab).mp hd),
        semiprime_integral_quotient_one ha hb hab hd⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact order_case hp hr hlt hprod
    · exact order_case hr hp hgt (by rwa [mul_comm])

end A400171
