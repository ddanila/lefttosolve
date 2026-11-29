import FixedRootCharges

namespace A398490

def denominatorPrime (i : Fin 4) : ℕ := (cancellationPrime i).natAbs

private theorem prime_cast (i : Fin 4) : (denominatorPrime i : ℤ) = cancellationPrime i := by
  fin_cases i <;> rfl

private theorem denominator_prime (i : Fin 4) : (denominatorPrime i).Prime := by
  fin_cases i <;> decide +kernel

private theorem valuation_denominator_power (i j : Fin 4) (e : ℕ) :
    padicValInt (denominatorPrime i) (cancellationPrime j ^ e) = if i = j then e else 0 := by
  let : Fact (denominatorPrime i).Prime := ⟨denominator_prime i⟩
  rw [← prime_cast j, ← Int.natCast_pow, padicValInt.of_nat, padicValNat.pow]
  by_cases h : i = j
  · subst j
    have hp := (denominator_prime i).one_lt
    rw [padicValNat.self hp, mul_one, if_pos rfl]
  · have hnd : ¬ denominatorPrime i ∣ denominatorPrime j := by
      fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide
    rw [padicValNat.eq_zero_of_not_dvd hnd, mul_zero, if_neg h]

private theorem valuation_denominator (i : Fin 4) (e : Fin 4 → ℕ) :
    padicValInt (denominatorPrime i) (∏ j, cancellationPrime j ^ e j) = e i := by
  let : Fact (denominatorPrime i).Prime := ⟨denominator_prime i⟩
  classical
  rw [valuation_product _ _ (fun j _ => pow_ne_zero _ (by fin_cases j <;> decide))]
  simp_rw [valuation_denominator_power, eq_comm (a := i)]
  simp

/-- For a product of oriented primitive chords, the absolute net charges are
the exponents of its odd short denominator. A nonzero charge yields a
nontrivial quadratic norm equation. -/
theorem short_norm_of_oriented_charges {ι : Type*} {d : ℕ} (hd : Squarefree d)
    (s : Finset ι) (a b M : ι → ℕ) (conjugate : ι → Bool) (e : ι → Fin 4 → ℕ)
    (r : Fin 4 → ℤ)
    (hroot : ∀ i ≠ 0, cancellationPrime i ∣ (r i)^2 + d)
    (hsimple : ∀ i ≠ 0, ¬ cancellationPrime i ∣ 2*r i)
    (hM : ∀ j ∈ s, M j ≠ 0) (hcop : ∀ j ∈ s, (a j).Coprime (b j))
    (hnorm : ∀ j ∈ s, (a j)^2+d*(b j)^2=(M j)^2)
    (he : ∀ j ∈ s, e j 0 ≤ 1)
    (hfactor : ∀ j ∈ s, (M j : ℤ) = ∏ i, cancellationPrime i ^ e j i)
    (C : Fin 4 → ℤ)
    (hC : ∀ i ≠ 0, C i = ∑ j ∈ s, orientedChordCharge (denominatorPrime i) (r i)
      (a j) (b j) (M j) (conjugate j))
    (hC0 : C 0 = 0) (hnonzero : ∃ i, C i ≠ 0) :
    ∃ x y : ℕ, 0 < y ∧ x^2 + d*y^2 = (2 * ∏ i, denominatorPrime i ^ (C i).natAbs)^2 := by
  classical
  let E (i : Fin 4) := ∑ j ∈ s, e j i
  let F (i : Fin 4) := E i - (C i).natAbs
  let u := ∏ j ∈ s, (⟨a j, if conjugate j then -(b j : ℤ) else (b j : ℤ)⟩ :
    Zsqrtd (-(d : ℤ)))
  have hval (i : Fin 4) (j : ι) (hj : j ∈ s) :
      padicValInt (denominatorPrime i) (M j : ℤ) = e j i := by
    rw [hfactor j hj, valuation_denominator]
  have hle (i : Fin 4) : (C i).natAbs ≤ E i := by
    by_cases hi : i = 0
    · simp [hi, hC0]
    rw [hC i hi]
    apply (Int.natAbs_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    dsimp [orientedChordCharge, valuationCharge]
    split <;> split <;> simp [hval i j hj]
  have odd (i : Fin 4) (hi : i ≠ 0) :=
    product_reduction_at_root (r := r i) s a b M conjugate (denominator_prime i)
      (by simpa only [prime_cast] using hroot i hi) (by simpa only [prime_cast] using hsimple i hi) hM hcop hnorm
  have hodd (i : Fin 4) (hi : i ≠ 0) :
      (cancellationPrime i ^ F i ∣ u.re ∧ cancellationPrime i ^ F i ∣ u.im) ∧
        (C i ≠ 0 → u.im ≠ 0) := by
    have hh := odd i hi
    dsimp only at hh
    simp_rw [prime_cast] at hh
    rw [← hC i hi] at hh
    have hv : ∑ j ∈ s, padicValInt (denominatorPrime i) (M j : ℤ) = E i :=
      Finset.sum_congr rfl (hval i)
    rw [hv] at hh
    exact ⟨hh.1 (F i) (by
      have hsplit := Nat.sub_add_cancel (hle i)
      have habs : |C i| = ((C i).natAbs : ℤ) := (Int.natCast_natAbs _).symm
      rw [habs]
      exact_mod_cast hsplit.le), hh.2⟩
  have htwo : cancellationPrime 0 ^ F 0 ∣ 2*u.re ∧ cancellationPrime 0 ^ F 0 ∣ 2*u.im := by
    have ht := cancel_product_two hd s a b M (fun j => e j 0) conjugate he (by
      intro j hj h'
      have hf := hfactor j hj
      rw [Fin.prod_univ_succ, h'] at hf
      exact_mod_cast (show (2 : ℤ) ∣ (M j : ℤ) by rw [hf]; simp [cancellationPrime])) hcop hnorm
    simpa only [F, hC0, Int.natAbs_zero, Nat.sub_zero, E, u, show cancellationPrime 0 = 2 by rfl] using ht
  have hdiv (i : Fin 4) :
      cancellationPrime i ^ F i ∣ 2*u.re ∧ cancellationPrime i ^ F i ∣ 2*u.im := by
    by_cases hi : i = 0
    · simpa only [hi] using htwo
    exact ⟨dvd_mul_of_dvd_right (hodd i hi).1.1 2, dvd_mul_of_dvd_right (hodd i hi).1.2 2⟩
  have hnonreal : u.im ≠ 0 := by
    obtain ⟨i, hi⟩ := hnonzero
    exact (hodd i (fun h => hi (h ▸ hC0))).2 hi
  have hden : (∏ j ∈ s, (M j : ℤ)) =
      (∏ i, cancellationPrime i ^ F i) * ((∏ i, denominatorPrime i ^ (C i).natAbs : ℕ) : ℤ) := by
    simp only [Nat.cast_prod, Nat.cast_pow, prime_cast, ← Finset.prod_mul_distrib, ← pow_add]
    calc
      _ = ∏ j ∈ s, ∏ i, cancellationPrime i ^ e j i := Finset.prod_congr rfl hfactor
      _ = ∏ i, ∏ j ∈ s, cancellationPrime i ^ e j i := Finset.prod_comm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Finset.prod_pow_eq_pow_sum, Nat.sub_add_cancel (hle i)]
  refine short_norm_of_prime_cancellations F u ?_ hden
    (fun i => (hdiv i).1) (fun i => (hdiv i).2) hnonreal
  exact rotation_product_norm s (fun j => a j)
    (fun j => if conjugate j then -(b j : ℤ) else (b j : ℤ)) (fun j => M j) (by
      intro j hj
      have h : (a j : ℤ)^2 + (d : ℤ)*(b j : ℤ)^2 = (M j : ℤ)^2 := by exact_mod_cast hnorm j hj
      cases hc : conjugate j <;> simpa [hc] using h)

end A398490
