import OddVolume

namespace A398490

private def augmented (v : Fin 4 → Fin 3 → ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => Fin.cases 1 (fun c => (v j c : ℝ)) i

private theorem augmented_det (v : Fin 4 → Fin 3 → ℤ) :
    (augmented v).det = (chargeVolume v : ℝ) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, augmented, Fin.cases_zero,
    Fin.cases_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_one]
  simp only [chargeVolume, signedMinors, det3, Fin.sum_univ_succ, Fin.sum_univ_zero]
  push_cast
  simp [Fin.succAbove]
  simp only [show ∀ f : Fin 3 → ℝ, Fin.cases 1 f (1 : Fin 4) = f 0 from fun _ => rfl,
    show ∀ f : Fin 3 → ℝ, Fin.cases 1 f (2 : Fin 4) = f 1 from fun _ => rfl]
  ring

/-- Four terms in a minimal dense relation have a nonzero maximal minor. -/
theorem minimal_four_has_minor (v : Fin 4 → Fin 3 → ℤ) (gain w : Fin 4 → ℝ)
    (hw : DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ w)
    (hmin : ∀ t ⊂ (Finset.univ : Finset (Fin 4)), ¬
      ∃ w' : Fin 4 → ℝ, DenseRelation (fun j c => (v j c : ℝ)) gain t w') :
    ∃ j, signedMinors v j ≠ 0 := by
  have hind : LinearIndependent ℝ (augmented v).col := by
    rw [Fintype.linearIndependent_iff]
    intro z hz
    have atrow (i : Fin 4) : ∑ j, z j * augmented v i j = 0 := by
      have h := congrFun hz i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply] using h
    have hmass : ∑ j, z j = 0 := by simpa [augmented] using atrow 0
    have hbalance (i : Fin 3) : ∑ j, z j * (v j i : ℝ) = 0 := by
      simpa [augmented] using atrow i.succ
    exact fun j => minimal_dense_relation_mass_unique (fun j c => (v j c : ℝ))
      gain Finset.univ w hw hmin z hbalance hmass j (Finset.mem_univ j)
  have hu : IsUnit (augmented v) :=
    Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hind)
  have hd := (hu.map Matrix.detMonoidHom).ne_zero
  change (augmented v).det ≠ 0 at hd
  rw [augmented_det] at hd
  by_contra! h
  exact hd (by simp [chargeVolume, h])

/-- The maximal minors of a positive minimal relation have one sign. -/
theorem minimal_four_minor_sign (v : Fin 4 → Fin 3 → ℤ) (gain w : Fin 4 → ℝ)
    (hw : DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ w)
    (hmin : ∀ t ⊂ (Finset.univ : Finset (Fin 4)), ¬
      ∃ w' : Fin 4 → ℝ, DenseRelation (fun j c => (v j c : ℝ)) gain t w') :
    (∀ j, 0 ≤ signedMinors v j) ∨ (∀ j, signedMinors v j ≤ 0) := by
  obtain ⟨q, hq⟩ := minimal_dense_relation_proportional (fun j c => (v j c : ℝ))
    gain Finset.univ w hw hmin (fun j => (signedMinors v j : ℝ))
    (fun c => by exact_mod_cast signed_minors_balance v c)
  rcases le_total 0 q with h | h
  · left
    intro j
    have hj := Finset.mem_univ j
    exact_mod_cast (hq j hj ▸ mul_nonneg h (hw.1 j hj).le : _)
  · right
    intro j
    have hj := Finset.mem_univ j
    exact_mod_cast (hq j hj ▸ mul_nonpos_of_nonpos_of_nonneg h (hw.1 j hj).le : _)

/-- A competing four-chord circuit generates a short vector supported
on the first prime, with its first coordinate either one or two. -/
theorem competing_circuit_short_vector (v : Fin 4 → Fin 3 → ℤ)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i)
    (hsign : (∀ j, 0 ≤ signedMinors v j) ∨ (∀ j, signedMinors v j ≤ 0))
    (hcompete : let m := ∑ j, primitiveCircuitWeight v j
      (77 ≤ m ∧ m % 2 = 1) ∨ 154 ≤ m) :
    ∃ (c : Fin 4 → ℤ) (e : ℕ), (e = 1 ∨ e = 2) ∧
      ∀ i, ∑ j, c j * v j i = if i = 0 then (e : ℤ) else 0 := by
  let e₀ : Fin 3 → ℤ := fun i => if i = 0 then 1 else 0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (circuit_divisor_smul_mem_span v e₀)
  refine ⟨c, circuitDivisor v, competing_circuit_small_index v hv hsign hcompete, fun i => ?_⟩
  have hi := congrFun hc i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Int.cast_id, e₀, mul_ite, mul_one, mul_zero]
    using hi

end A398490
