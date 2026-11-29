import PositiveCircuits

namespace A398490

def det3 (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
    a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

def signedMinors (v : Fin 4 → Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![det3 (v 1) (v 2) (v 3), -det3 (v 0) (v 2) (v 3),
    det3 (v 0) (v 1) (v 3), -det3 (v 0) (v 1) (v 2)]

theorem signed_minors_balance (v : Fin 4 → Fin 3 → ℤ) (c : Fin 3) :
    ∑ j, signedMinors v j * v j c = 0 := by
  fin_cases c <;> simp [Fin.sum_univ_succ, signedMinors, det3] <;> ring

def circuitDivisor (v : Fin 4 → Fin 3 → ℤ) : ℕ :=
  ((signedMinors v 0).natAbs.gcd (signedMinors v 1).natAbs).gcd
    ((signedMinors v 2).natAbs.gcd (signedMinors v 3).natAbs)

def primitiveCircuitWeight (v : Fin 4 → Fin 3 → ℤ) (j : Fin 4) : ℕ :=
  (signedMinors v j).natAbs / circuitDivisor v

theorem circuitDivisor_dvd (v : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    circuitDivisor v ∣ (signedMinors v j).natAbs := by
  unfold circuitDivisor
  fin_cases j
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)

/-- The absolute maximal minors divided by their gcd give the primitive
positive dependence, preserving the original gain inequality. -/
theorem dense_relation_of_primitive_minors (v : Fin 4 → Fin 3 → ℤ) (gain w : Fin 4 → ℝ)
    (hw : DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ w)
    (hmin : ∀ t ⊂ (Finset.univ : Finset (Fin 4)), ¬
      ∃ w' : Fin 4 → ℝ, DenseRelation (fun j c => (v j c : ℝ)) gain t w')
    (hnz : ∃ j, signedMinors v j ≠ 0) :
    DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ
      (fun j => (primitiveCircuitWeight v j : ℝ)) := by
  obtain ⟨q, hq⟩ := minimal_dense_relation_proportional (fun j c => (v j c : ℝ))
    gain Finset.univ w hw hmin (fun j => (signedMinors v j : ℝ))
    (fun c => by exact_mod_cast signed_minors_balance v c)
  have hq0 : q ≠ 0 := by
    obtain ⟨j, hj⟩ := hnz
    intro he
    have he' := hq j (Finset.mem_univ j)
    rw [he, zero_mul] at he'
    exact hj (by exact_mod_cast he')
  have hg0 : circuitDivisor v ≠ 0 := by
    obtain ⟨j, hj⟩ := hnz
    intro he
    have h := circuitDivisor_dvd v j
    rw [he, zero_dvd_iff, Int.natAbs_eq_zero] at h
    exact hj h
  have hg : 0 < (circuitDivisor v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hg0
  let scale := |q| / (circuitDivisor v : ℝ)
  have hs : 0 < scale := div_pos (abs_pos.mpr hq0) hg
  have hweight (j : Fin 4) (hj : j ∈ (Finset.univ : Finset (Fin 4))) :
      (primitiveCircuitWeight v j : ℝ) = scale * w j := by
    have hdiv := Nat.div_mul_cancel (circuitDivisor_dvd v j)
    have hc : (primitiveCircuitWeight v j : ℝ) * (circuitDivisor v : ℝ) =
        ((signedMinors v j).natAbs : ℝ) := by exact_mod_cast hdiv
    have habs : ((signedMinors v j).natAbs : ℝ) = |(signedMinors v j : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have he := hc.trans habs
    rw [hq j hj, abs_mul, abs_of_pos (hw.1 j hj)] at he
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hg.ne').mpr he
  refine ⟨fun j hj => by dsimp only; rw [hweight j hj]; exact mul_pos hs (hw.1 j hj), ?_, ?_⟩
  · intro c
    rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => x * v j c) (hweight j hj))]
    simp only [mul_assoc, ← Finset.mul_sum, hw.2.1 c, mul_zero]
  · rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => x * gain j) (hweight j hj))]
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_pos hs hw.2.2

private theorem det_smul_mem {S : Submodule ℤ (Fin 3 → ℤ)}
    {a b c : Fin 3 → ℤ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (x : Fin 3 → ℤ) :
    det3 a b c • x ∈ S := by
  have h : det3 a b c • x = det3 x b c • a + det3 a x c • b + det3 a b x • c := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, det3] <;> ring
  rw [h]
  exact S.add_mem (S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)) (S.smul_mem _ hc)

private theorem gcd_smul_mem {S : Submodule ℤ (Fin 3 → ℤ)} {a b : ℤ} {x : Fin 3 → ℤ}
    (ha : a • x ∈ S) (hb : b • x ∈ S) : (a.gcd b : ℤ) • x ∈ S := by
  rw [Int.gcd_eq_gcd_ab, add_smul, mul_comm a, mul_comm b, mul_smul, mul_smul]
  exact S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)

/-- The gcd of the maximal minors times any integer vector belongs to
the integer span of the circuit vectors. -/
theorem circuit_divisor_smul_mem_span (v : Fin 4 → Fin 3 → ℤ) (x : Fin 3 → ℤ) :
    (circuitDivisor v : ℤ) • x ∈ Submodule.span ℤ (Set.range v) := by
  let S := Submodule.span ℤ (Set.range v)
  have hv (j : Fin 4) : v j ∈ S := Submodule.subset_span (Set.mem_range_self j)
  have h (j : Fin 4) : signedMinors v j • x ∈ S := by
    fin_cases j
    · exact det_smul_mem (hv 1) (hv 2) (hv 3) x
    · change (-det3 (v 0) (v 2) (v 3)) • x ∈ S
      rw [neg_smul]
      exact S.neg_mem (det_smul_mem (hv 0) (hv 2) (hv 3) x)
    · exact det_smul_mem (hv 0) (hv 1) (hv 3) x
    · change (-det3 (v 0) (v 1) (v 2)) • x ∈ S
      rw [neg_smul]
      exact S.neg_mem (det_smul_mem (hv 0) (hv 1) (hv 2) x)
  exact gcd_smul_mem (gcd_smul_mem (h 0) (h 1)) (gcd_smul_mem (h 2) (h 3))

end A398490
