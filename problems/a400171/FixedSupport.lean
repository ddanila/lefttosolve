import OMAStatements.S_oeis_a400171
import Mathlib

open OMA.S_oeis_a400171

namespace A400171

/-- For every fixed degree and coefficient, the primorial eventually
exceeds the corresponding monomial. -/
theorem primorial_exceeds_monomial (d C : ℕ) :
    ∃ N : ℕ, ∀ r ≥ N, C * r ^ d < primorial (r - 1) := by
  induction d generalizing C with
  | zero =>
    obtain ⟨p, hpC, hp⟩ := Nat.exists_infinite_primes (C + 1)
    refine ⟨p + 1, fun r hr => ?_⟩
    have hdiv : p ∣ primorial (r - 1) := hp.dvd_primorial_iff.mpr (by omega)
    have hle := Nat.le_of_dvd (primorial_pos (r - 1)) hdiv
    simp only [pow_zero, mul_one]
    omega
  | succ d ih =>
    obtain ⟨N, hN⟩ := ih (2 ^ (d + 1) * C)
    refine ⟨2 * (N + 1) + 1, fun r hr => ?_⟩
    let n := (r - 1) / 2
    have hn : n ≠ 0 := by dsimp [n]; omega
    have hNn : N ≤ n + 1 := by dsimp [n]; omega
    have hbound : r ≤ 2 * (n + 1) := by dsimp [n]; omega
    have hpast := hN (n + 1) hNn
    rw [Nat.add_sub_cancel] at hpast
    obtain ⟨p, hp, hpn, hpmax⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
    have hpdiv : p ∣ primorial (r - 1) :=
      hp.dvd_primorial_iff.mpr (by dsimp [n] at hpmax; omega)
    have hndiv : primorial n ∣ primorial (r - 1) := primorial_dvd_primorial (by dsimp [n]; omega)
    have hcop : p.Coprime (primorial n) := hp.coprime_iff_not_dvd.mpr
      (fun hd => hpn.not_ge (hp.dvd_primorial_iff.mp hd))
    have hlarge := Nat.le_of_dvd (primorial_pos (r - 1))
      (hcop.mul_dvd_of_dvd_of_dvd hpdiv hndiv)
    calc
      C * r ^ (d + 1) ≤ C * (2 * (n + 1)) ^ (d + 1) :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbound _)
      _ = (2 ^ (d + 1) * C * (n + 1) ^ d) * (n + 1) := by
        rw [mul_pow, pow_succ (n + 1) d]
        ring
      _ < primorial n * (n + 1) := Nat.mul_lt_mul_of_pos_right hpast (by omega)
      _ ≤ p * primorial n := by
        rw [mul_comm (primorial n)]
        exact Nat.mul_le_mul_right _ hpn
      _ ≤ primorial (r - 1) := hlarge

/-- Bounded exponents and a fixed number of distinct prime factors give
only finitely many inputs with an integral quotient. -/
theorem finite_fixed_support_bounded_exponents (m E : ℕ) :
    {k : ℕ | 1 < k ∧ (∀ p, k.factorization p ≤ E) ∧ k.primeFactors.card = m ∧
      primorialLog k ∣ arithmeticDerivative k}.Finite := by
  obtain ⟨N, hN⟩ := primorial_exceeds_monomial (E * m) (m * E)
  refine (Set.finite_Iic (N ^ (E * m))).subset ?_
  intro k hk
  obtain ⟨hk₁, hfact, hcard, hdvd⟩ := hk
  have hk₀ : k ≠ 0 := by omega
  have hprod : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (· ^ ·)]
    exact Nat.prod_factorization_pow_eq_self hk₀
  have hnonempty : k.primeFactors.Nonempty := by
    by_contra! h
    rw [h, Finset.prod_empty] at hprod
    omega
  let r := k.primeFactors.max' hnonempty
  have hrmem : r ∈ k.primeFactors := Finset.max'_mem _ _
  have hrprime := Nat.prime_of_mem_primeFactors hrmem
  have hrpos : 0 < k.factorization r :=
    hrprime.factorization_pos_of_dvd hk₀ (Nat.dvd_of_mem_primeFactors hrmem)
  have hk_r : k ≤ r ^ (E * m) := by
    calc
      k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := hprod.symm
      _ ≤ ∏ _p ∈ k.primeFactors, r ^ E := by
        apply Finset.prod_le_prod'
        intro p hp
        exact (Nat.pow_le_pow_left (Finset.le_max' _ p hp) _).trans
          (Nat.pow_le_pow_right hrprime.pos (hfact p))
      _ = r ^ (E * m) := by simp [hcard, pow_mul]
  have hderiv : arithmeticDerivative k ≤ m * E * r ^ (E * m) := by
    unfold arithmeticDerivative
    calc
      _ ≤ ∑ _p ∈ k.primeFactors, E * r ^ (E * m) := by
        apply Finset.sum_le_sum
        intro p _
        calc
          k.factorization p * (k / p) ≤ E * k :=
            Nat.mul_le_mul (hfact p) (Nat.div_le_self _ _)
          _ ≤ E * r ^ (E * m) := Nat.mul_le_mul_left E hk_r
      _ = m * E * r ^ (E * m) := by simp [hcard, mul_assoc]
  have hlog : primorial (r - 1) ≤ primorialLog k := by
    unfold primorialLog
    have hsingle := Finset.single_le_sum (s := k.primeFactors)
      (f := fun p => k.factorization p * primorial (p - 1))
      (fun p _ => Nat.zero_le _) hrmem
    have hterm : primorial (r - 1) ≤ k.factorization r * primorial (r - 1) := by
      simpa using Nat.mul_le_mul_right (primorial (r - 1)) hrpos
    exact hterm.trans hsingle
  have hDpos : 0 < arithmeticDerivative k := by
    unfold arithmeticDerivative
    have hsingle := Finset.single_le_sum (s := k.primeFactors)
      (f := fun p => k.factorization p * (k / p)) (fun p _ => Nat.zero_le _) hrmem
    have hdiv : 0 < k / r := Nat.div_pos
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hrmem)) hrprime.pos
    exact (Nat.mul_pos hrpos hdiv).trans_le hsingle
  have hrN : r < N := by
    by_contra! hrbig
    have hlarge := hN r hrbig
    exact hlarge.not_ge (hlog.trans ((Nat.le_of_dvd hDpos hdvd).trans hderiv))
  exact hk_r.trans (Nat.pow_le_pow_left hrN.le (E * m))

/-- At a fixed number of distinct factors, only finitely many squarefree
inputs can satisfy the logarithm divisibility premise. -/
theorem finite_squarefree_fixed_support (m : ℕ) :
    {k : ℕ | 1 < k ∧ Squarefree k ∧ k.primeFactors.card = m ∧
      primorialLog k ∣ arithmeticDerivative k}.Finite := by
  refine (finite_fixed_support_bounded_exponents m 1).subset ?_
  intro k hk
  obtain ⟨hk₁, hsf, hcard, hdvd⟩ := hk
  exact ⟨hk₁, (Nat.squarefree_iff_factorization_le_one hsf.ne_zero).mp hsf, hcard, hdvd⟩

/-- An odd input with an integral quotient has an even number of prime
factors counted with multiplicity. -/
theorem even_total_exponent_of_odd_of_log_dvd {k : ℕ} (hk : Odd k)
    (hdvd : primorialLog k ∣ arithmeticDerivative k) :
    Even (∑ p ∈ k.primeFactors, k.factorization p) := by
  have hlog : 2 ∣ primorialLog k := by
    apply Finset.dvd_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hodd := hk.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hlt : 2 < p := by
      have := hprime.two_le
      have := Nat.odd_iff.mp hodd
      omega
    exact dvd_mul_of_dvd_right (Nat.prime_two.dvd_primorial_iff.mpr (by omega)) _
  have hmod : (arithmeticDerivative k) % 2 =
      (∑ p ∈ k.primeFactors, k.factorization p) % 2 := by
    unfold arithmeticDerivative
    suffices ∀ s : Finset ℕ, s ⊆ k.primeFactors →
        (∑ p ∈ s, k.factorization p * (k / p)) % 2 =
          (∑ p ∈ s, k.factorization p) % 2 from this _ (by rfl)
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      intro hs
      have hp : p ∈ k.primeFactors := hs (Finset.mem_insert_self _ _)
      have hsub : s ⊆ k.primeFactors := fun q hq => hs (Finset.mem_insert_of_mem hq)
      have hquot : (k / p) % 2 = 1 :=
        Nat.odd_iff.mp (hk.of_dvd_nat ⟨p, by
          rw [mul_comm, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]⟩)
      simp only [Finset.sum_insert hps]
      rw [Nat.add_mod, Nat.mul_mod, hquot, mul_one, Nat.mod_mod, ih hsub,
        ← Nat.add_mod]
  exact Nat.even_iff.mpr (hmod ▸ Nat.dvd_iff_mod_eq_zero.mp (hlog.trans hdvd))

end A400171
