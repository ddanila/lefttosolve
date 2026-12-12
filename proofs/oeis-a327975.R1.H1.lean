import OMAReductions.R_oeis_a327975_R1

/-!
Sharp inverse bound for the arithmetic derivative. For a prime divisor p
and a prime q dividing n/p, the derivative pays for both n/p and p,
including the repeated prime case. Equality occurs at prime squares.
-/

open Finset OMA.S_oeis_a327975

theorem OMA.solution : OMA.R_oeis_a327975_R1.H1 := by
  intro n hn
  have pos : 1 < n := by
    by_contra! h
    interval_cases n <;> simp [arithDeriv] at hn
  have nz : n ≠ 0 := by omega
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have e := Nat.mul_div_cancel' d
  have hq : n/p ≠ 1 := by
    intro h
    rw [h,mul_one] at e
    subst n
    simp [arithDeriv,hp.primeFactors,hp.factorization_self,Nat.div_self hp.pos] at hn
  obtain ⟨q,pr,dq⟩ := Nat.exists_prime_and_dvd hq
  have prod := (Nat.dvd_div_iff_mul_dvd d).mp dq
  have d' : q ∣ n := dvd_trans (dvd_mul_left _ _) prod
  have le : p ≤ n/q := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) d') pr.pos)
    (Nat.dvd_div_of_mul_dvd (by rwa [mul_comm]))
  let f (r : ℕ) := n/r * n.factorization r
  have mem := Nat.mem_primeFactors.mpr ⟨hp,d,nz⟩
  have lo : n/p + p ≤ arithDeriv n := by
    by_cases eq : p = q
    · subst q
      have two : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization nz).mp
        (by rwa [pow_two])
      exact le_trans (show n/p+p ≤ n/p * 2 by omega) ((Nat.mul_le_mul_left _ two).trans
        (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) mem))
    · have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
        intro r hr
        simp only [mem_insert,mem_singleton] at hr
        rcases hr with rfl|rfl
        · exact mem
        · exact Nat.mem_primeFactors.mpr ⟨pr,d',nz⟩
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair eq] at h
      have term (r : ℕ) (hr : r.Prime) (dr : r ∣ n) : n/r ≤ f r :=
        Nat.le_mul_of_pos_right _ ((hr.pow_dvd_iff_le_factorization nz).mp (by simpa using dr))
      exact (Nat.add_le_add (term _ hp d) (le.trans (term _ pr d'))).trans h
  exact le_trans (by
    have am (a b : ℕ) : 4*(a*b) ≤ (b+a)^2 := by
      zify
      nlinarith [sq_nonneg ((a : ℤ) - b)]
    simpa only [e] using am p (n/p) : 4*n ≤ (n/p+p)^2)
    (Nat.pow_le_pow_left lo 2)
