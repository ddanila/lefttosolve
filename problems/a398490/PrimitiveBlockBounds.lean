import BlockCircuits
import PolygonBlocks

namespace A398490

open scoped Real

private theorem exists_family {ι : Type*} {d : ℕ} (hd : Squarefree d)
    (a b M : ι → ℕ) (θ : ι → ℝ)
    (hM : ∀ j, 0 < M j) (hdiv : ∀ j, M j ∣ 2 * 20119349125)
    (hcop : ∀ j, (a j).Coprime (b j)) (hnorm : ∀ j, (a j)^2+d*(b j)^2=(M j)^2)
    (hθ : ∀ j, 0 < θ j) (hle : ∀ j, θ j ≤ π)
    (hsin : ∀ j, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ)) :
    ∃ P : ChordFamily ι d, P.angle = θ ∧
      ∀ j (i : Fin 3), |P.charge j i.succ| ≤ chargeLimit i := by
  classical
  choose e₂ e₅ e₁₇ e₁₈₁ h₂ h₅ h₁₇ h₁₈₁ hf using
    (fun j => denominator_powers (hdiv j))
  let e (j : ι) : Fin 4 → ℕ := ![e₂ j, e₅ j, e₁₇ j, e₁₈₁ j]
  have hfactor (j : ι) : (M j : ℤ) = ∏ i, cancellationPrime i ^ e j i := by
    have hh : (M j : ℤ) = 2^(e₂ j) * 5^(e₅ j) * 17^(e₁₇ j) * 181^(e₁₈₁ j) := by
      exact_mod_cast hf j
    simpa [cancellationPrime, e, Fin.prod_univ_succ, mul_assoc] using hh
  have chooseRoot (i : Fin 4) : ∃ r : ℤ, i ≠ 0 → (∃ j, 0 < e j i) →
      cancellationPrime i ∣ r^2+d ∧ ¬ cancellationPrime i ∣ 2*r := by
    by_cases h : i ≠ 0 ∧ ∃ j, 0 < e j i
    · obtain ⟨hi, j, hj⟩ := h
      have hp : cancellationPrime i ∣ (M j : ℤ) := by
        rw [hfactor]
        exact (dvd_pow_self _ hj.ne').trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have hp' : denominatorPrime i ∣ M j := by
        rw [← prime_cast] at hp
        exact_mod_cast hp
      have hs := splitTest_of_primitive_denominator hd (denominator_prime i)
        (hM j) hp' (hcop j) (hnorm j)
      obtain ⟨r, hr, hcheck⟩ := List.any_eq_true.mp hs
      have hlt := List.mem_range.mp hr
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcheck
      refine ⟨r, fun _ _ => ⟨?_, ?_⟩⟩
      · rw [← prime_cast]
        rw [pow_two]
        exact_mod_cast (Nat.dvd_of_mod_eq_zero hcheck.2 : denominatorPrime i ∣ r*r+d)
      · intro hbad
        rw [← prime_cast] at hbad
        have hbad' : denominatorPrime i ∣ 2*r := by exact_mod_cast hbad
        have hp2 : ¬ denominatorPrime i ∣ 2 := by
          fin_cases i <;> first | exact (hi rfl).elim | decide
        exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hcheck.1) hlt)
          (((denominator_prime i).dvd_mul.mp hbad').resolve_left hp2)
    · exact ⟨0, fun hi hj => (h ⟨hi, hj⟩).elim⟩
  choose root hr using chooseRoot
  let P : ChordFamily ι d :=
    ⟨a, b, M, θ, e, root, hM, hcop, hnorm, hfactor, h₂, hr, hθ, hle, hsin⟩
  refine ⟨P, rfl, fun j i => ?_⟩
  rw [P.abs_charge j i.succ (Fin.succ_ne_zero _)]
  fin_cases i
  · change (e₅ j : ℤ) ≤ 3
    exact_mod_cast h₅ j
  · change (e₁₇ j : ℤ) ≤ 3
    exact_mod_cast h₁₇ j
  · change (e₁₈₁ j : ℤ) ≤ 2
    exact_mod_cast h₁₈₁ j

private theorem score_fields_image : Finset.univ.image scoreField = candidateFields := by decide

/-- Every primitive squarefree block at the counterexample radius satisfies
the common side-count bound. -/
theorem primitive_block_density {d k : ℕ} (hd : Squarefree d)
    (a b M : Fin k → ℕ) (θ : Fin k → ℝ) (q : ℤ)
    (hM : ∀ j, 0 < M j) (hdiv : ∀ j, M j ∣ 2 * 20119349125)
    (ha : ∀ j, 0 < a j) (hcop : ∀ j, (a j).Coprime (b j))
    (hnorm : ∀ j, (a j)^2+d*(b j)^2=(M j)^2)
    (hθ : ∀ j, 0 < θ j) (hle : ∑ j, θ j ≤ π)
    (hquad : ∑ j, θ j = (q : ℝ)*π/2)
    (hsin : ∀ j, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ)) :
    (k : ℝ) ≤ 49 * ∑ j, θ j := by
  by_cases hc : d ∈ candidateFields
  · rw [← score_fields_image] at hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact certified_field_bound i a b M θ q hM hdiv ha hcop hnorm hθ hle hquad hsin
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact hc (by decide)
  have hj (j : Fin k) : θ j ≤ π :=
    (Finset.single_le_sum (fun i _ => (hθ i).le) (Finset.mem_univ j)).trans hle
  obtain ⟨P, hP, hb⟩ := exists_family hd a b M θ hM hdiv hcop hnorm hθ hj hsin
  subst θ
  by_cases h3 : d = 3
  · subst d
    exact P.eisenstein_block_density (fun j => (hb j 2).trans (by decide)) q hquad
  · by_contra! h
    exact hc (P.ordinary_dense_mem_candidates hd hd1 h3 hb q hquad h)

end A398490
