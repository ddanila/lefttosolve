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

/-- At a fixed number of distinct factors, only finitely many squarefree
inputs can satisfy the logarithm divisibility premise. -/
theorem finite_squarefree_fixed_support (m : ℕ) :
    {k : ℕ | 1 < k ∧ Squarefree k ∧ k.primeFactors.card = m ∧
      primorialLog k ∣ arithmeticDerivative k}.Finite := by
  obtain ⟨N, hN⟩ := primorial_exceeds_monomial m m
  refine (Set.finite_Iic (N ^ m)).subset ?_
  intro k hk
  obtain ⟨hk₁, hsf, hcard, hdvd⟩ := hk
  have hnonempty : k.primeFactors.Nonempty := by
    by_contra! h
    have hp := Nat.prod_primeFactors_of_squarefree hsf
    rw [h, Finset.prod_empty] at hp
    omega
  let r := k.primeFactors.max' hnonempty
  have hrmem : r ∈ k.primeFactors := Finset.max'_mem _ _
  have hrprime := Nat.prime_of_mem_primeFactors hrmem
  have hfact (p : ℕ) : k.factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one hsf.ne_zero).mp hsf p
  have hrone : k.factorization r = 1 := by
    have hpos := hrprime.factorization_pos_of_dvd hsf.ne_zero (Nat.dvd_of_mem_primeFactors hrmem)
    have := hfact r
    omega
  have hk_r : k ≤ r ^ m := by
    calc
      k = ∏ p ∈ k.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsf).symm
      _ ≤ ∏ _p ∈ k.primeFactors, r :=
        Finset.prod_le_prod' fun p hp => Finset.le_max' _ p hp
      _ = r ^ m := by simp [hcard]
  have hderiv : arithmeticDerivative k ≤ m * r ^ m := by
    unfold arithmeticDerivative
    calc
      _ ≤ ∑ _p ∈ k.primeFactors, r ^ m := by
        apply Finset.sum_le_sum
        intro p _
        calc
          k.factorization p * (k / p) ≤ 1 * k :=
            Nat.mul_le_mul (hfact p) (Nat.div_le_self _ _)
          _ = k := one_mul _
          _ ≤ r ^ m := hk_r
      _ = m * r ^ m := by simp [hcard]
  have hlog : primorial (r - 1) ≤ primorialLog k := by
    unfold primorialLog
    have hsingle := Finset.single_le_sum (s := k.primeFactors)
      (f := fun p => k.factorization p * primorial (p - 1))
      (fun p _ => Nat.zero_le _) hrmem
    simpa [hrone] using hsingle
  have hDpos : 0 < arithmeticDerivative k := by
    unfold arithmeticDerivative
    have hsingle := Finset.single_le_sum (s := k.primeFactors)
      (f := fun p => k.factorization p * (k / p)) (fun p _ => Nat.zero_le _) hrmem
    have hdiv : 0 < k / r := Nat.div_pos
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hrmem)) hrprime.pos
    exact (by simpa [hrone] using hdiv : 0 < k.factorization r * (k / r)).trans_le hsingle
  have hrN : r < N := by
    by_contra! hrbig
    have hlarge := hN r hrbig
    exact hlarge.not_ge (hlog.trans ((Nat.le_of_dvd hDpos hdvd).trans hderiv))
  exact hk_r.trans (Nat.pow_le_pow_left hrN.le m)

end A400171
