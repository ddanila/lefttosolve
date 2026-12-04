import OMAStatements.S_mo_401778

namespace CoxeterQuiver

open Matrix Polynomial OMA.S_mo_401778

private theorem pow_entry_eq_zero {n : ℕ} (A : Mat n ℕ) (hA : Ordered A)
    (k : ℕ) (i j : Fin n) (h : j.val < i.val + k) : (A ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
      rw [pow_zero, Matrix.one_apply_ne]
      intro heq
      subst j
      omega
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hil : l.val < i.val + k
      · rw [ih i l hil, zero_mul]
      · have hjl : j ≤ l := Fin.le_iff_val_le_val.mpr (by omega)
        rw [hA l j hjl, mul_zero]

private theorem pow_dimension_eq_zero {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) :
    A ^ n = 0 := by
  ext i j
  exact pow_entry_eq_zero A hA n i j (by have := j.isLt; omega)

private theorem entry_le_cartan {n : ℕ} (A : Mat n ℕ) (i j : Fin n) :
    A i j ≤ cartan A i j := by
  rw [cartan, Matrix.sum_apply]
  have hn : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by have := i.isLt; omega)
  simpa only [pow_one] using
    (Finset.single_le_sum (f := fun k : ℕ => (A ^ k) i j) (fun _ _ => Nat.zero_le _) hn)

private theorem cartan_diagonal {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) (i : Fin n) :
    cartan A i i = 1 := by
  rw [cartan, Matrix.sum_apply, Finset.sum_range_succ']
  simp only [pow_zero, Matrix.one_apply_eq, add_eq_right]
  exact Finset.sum_eq_zero fun k _ => pow_entry_eq_zero A hA (k+1) i i (by omega)

private theorem cartan_inverse {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) :
    (integral (cartan A))⁻¹ = 1 - integral A := by
  let castMatrix : Mat n ℕ →+* Mat n ℤ := (Nat.castRingHom ℤ).mapMatrix
  have hc : integral (cartan A) = ∑ k ∈ Finset.range (n+1), (integral A)^k := by
    change castMatrix (∑ k ∈ Finset.range (n+1), A^k) = ∑ k ∈ Finset.range (n+1), (castMatrix A)^k
    simp only [map_sum, map_pow]
  have hz : (integral A)^n = 0 := by
    change (castMatrix A)^n = 0
    rw [← map_pow, pow_dimension_eq_zero A hA, map_zero]
  apply Matrix.inv_eq_right_inv
  rw [hc, geom_sum_mul_neg, pow_succ, hz, zero_mul, sub_zero]

private theorem coxeter_trace {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) :
    (coxeter A).trace =
      (∑ i : Fin n, ∑ j : Fin n, (A i j : ℤ) * (cartan A i j : ℤ)) - n := by
  rw [coxeter, cartan_inverse A hA, sub_mul, one_mul, neg_sub]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Finset.sum_sub_distrib,
    Matrix.mul_apply, Matrix.transpose_apply, integral, Matrix.map_apply,
    cartan_diagonal A hA, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin]

private theorem entry_sq_le_trace {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) (i j : Fin n) :
    (A i j : ℤ)^2 ≤ (n : ℤ) + (coxeter A).trace := by
  rw [coxeter_trace A hA, add_sub_cancel]
  have h₁ : (A i j : ℤ)^2 ≤ (A i j : ℤ) * (cartan A i j : ℤ) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast entry_le_cartan A i j) (by positivity)
  have h₂ : (A i j : ℤ) * (cartan A i j : ℤ) ≤ ∑ l : Fin n, (A i l : ℤ) * (cartan A i l : ℤ) :=
    Finset.single_le_sum (f := fun l => (A i l : ℤ) * (cartan A i l : ℤ))
      (fun l _ => by positivity) (Finset.mem_univ j)
  have h₃ : (∑ l : Fin n, (A i l : ℤ) * (cartan A i l : ℤ)) ≤
      ∑ k : Fin n, ∑ l : Fin n, (A k l : ℤ) * (cartan A k l : ℤ) :=
    Finset.single_le_sum (f := fun k => ∑ l : Fin n, (A k l : ℤ) * (cartan A k l : ℤ))
      (fun k _ => Finset.sum_nonneg fun l _ => by positivity) (Finset.mem_univ i)
  exact h₁.trans (h₂.trans h₃)

theorem realization_entry_bound (p : ℤ[X]) (A : Mat p.natDegree ℕ) (hA : realizes p A)
    (i j : Fin p.natDegree) : A i j ≤ p.natDegree + (p.coeff (p.natDegree - 1)).natAbs := by
  let : Nonempty (Fin p.natDegree) := ⟨i⟩
  have ht := Matrix.trace_eq_neg_charpoly_coeff (coxeter A)
  change (coxeter A).trace = -((polynomial A).coeff (Fintype.card (Fin p.natDegree) - 1)) at ht
  rw [hA.2.2, Fintype.card_fin] at ht
  have hb := entry_sq_le_trace A hA.1 i j
  rw [ht] at hb
  have hc : -(p.coeff (p.natDegree - 1)) ≤ ((p.coeff (p.natDegree - 1)).natAbs : ℤ) := by
    omega
  have hentry : (A i j : ℤ) ≤ (A i j : ℤ)^2 := by
    by_cases hz : A i j = 0
    · simp [hz]
    · have hp : (1 : ℤ) ≤ A i j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      nlinarith
  exact_mod_cast (show (A i j : ℤ) ≤ (p.natDegree : ℤ) + (p.coeff (p.natDegree - 1)).natAbs by
    linarith)

end CoxeterQuiver

namespace CoxeterQuiver

open Matrix Polynomial OMA.S_mo_401778

theorem polynomial_eq_iff_det_samples (p : ℤ[X]) (A : Mat p.natDegree ℕ) (hA : Ordered A) :
    polynomial A = p ↔ ∀ t : Fin (p.natDegree + 1),
      (Matrix.scalar _ (t.val : ℤ) +
        (1 - integral A) * (integral (cartan A))ᵀ).det = p.eval (t.val : ℤ) := by
  have heval (t : ℤ) : (polynomial A).eval t =
      (Matrix.scalar _ t + (1 - integral A) * (integral (cartan A))ᵀ).det := by
    rw [polynomial, Matrix.eval_charpoly, coxeter, cartan_inverse A hA, sub_neg_eq_add]
  constructor
  · intro h t
    rw [← heval, h]
  · intro h
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (polynomial A) p
      (f := fun t : Fin (p.natDegree + 1) => (t.val : ℤ))
    · intro i j hij
      exact Fin.ext (Int.ofNat.inj hij)
    · intro t
      rw [heval]
      exact h t
    · simp [polynomial]

end CoxeterQuiver
