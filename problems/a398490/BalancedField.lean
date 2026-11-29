import FieldScores
import UpperBounds

namespace A398490

open scoped Real

private theorem chord_scores_with_diameter {i : Fin 8} {M a b : ℕ}
    (hM : 0 < M) (hdiv : M ∣ 2 * 20119349125) (ha : 0 < a)
    (hcop : a.Coprime b) (hnorm : a^2 + scoreField i * b^2 = M^2) :
    ∃ e₂ e₅ e₁₇ e₁₈₁ : ℕ, M = 2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁ ∧
      scoreFloor i * (M : ℤ) ≤ primeCharge i e₅ e₁₇ e₁₈₁ a b * (M : ℤ) +
        angleWeight i * (a : ℤ) ∧
      2 * scoreFloor i ≤ -2 * primeCharge i e₅ e₁₇ e₁₈₁ a b + 3 * angleWeight i := by
  by_cases hb : b = 0
  · subst b
    have ha' : a = 1 := (Nat.coprime_zero_right a).mp hcop
    subst a
    have hm : M = 1 := by norm_num at hnorm; nlinarith
    subst M
    refine ⟨0, 0, 0, 0, by simp, ?_, ?_⟩
    all_goals fin_cases i <;> norm_num [primeCharge, signedPower, scoreFloor, angleWeight]
  · obtain ⟨e₂, e₅, e₁₇, e₁₈₁, _, _, _, _, hf, hminor, hmajor⟩ :=
      primitive_chord_scores hM hdiv ha (Nat.pos_of_ne_zero hb) hcop hnorm
    exact ⟨e₂, e₅, e₁₇, e₁₈₁, hf, hminor, hmajor⟩

/-- The verified field tables give the side-count bound once prime balance
has been proved for the block. -/
theorem field_bound_of_balance {k : ℕ} (i : Fin 8) (a b M : Fin k → ℕ)
    (angle : Fin k → ℝ)
    (hM : ∀ j, 0 < M j) (hdiv : ∀ j, M j ∣ 2 * 20119349125)
    (ha : ∀ j, 0 < a j)
    (hcoprime : ∀ j, (a j).Coprime (b j))
    (hnorm : ∀ j, (a j)^2 + scoreField i*(b j)^2 = (M j)^2)
    (hangle : ∀ j, 0 < angle j)
    (hsin : ∀ j, Real.sin (angle j) = (a j : ℝ) / (M j : ℝ))
    (hbalance : ∀ e₂ e₅ e₁₇ e₁₈₁ : Fin k → ℕ,
      (∀ j, M j = 2^(e₂ j) * 5^(e₅ j) * 17^(e₁₇ j) * 181^(e₁₈₁ j)) →
      (∑ j, if angle j ≤ π / 2 then primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j)
        else -primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j)) = 0) :
    (k : ℝ) ≤ 49 * ∑ j, angle j := by
  choose e₂ e₅ e₁₇ e₁₈₁ hfactor hminor hmajor using
    (fun j => chord_scores_with_diameter (hM j) (hdiv j) (ha j) (hcoprime j) (hnorm j))
  have hw : 0 ≤ angleWeight i := by fin_cases i <;> decide
  have hf : 0 < (scoreFloor i : ℝ) := by fin_cases i <;> norm_num [scoreFloor]
  have hwf : (angleWeight i : ℝ) ≤ 49 * (scoreFloor i : ℝ) := by
    fin_cases i <;> norm_num [angleWeight, scoreFloor]
  have hscore := bound_from_integer_scores a M angle
    (fun j => primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j))
    (angleWeight i) (scoreFloor i) hw hM hangle hsin
    (hbalance e₂ e₅ e₁₇ e₁₈₁ hfactor) hminor hmajor
  have hsum : 0 ≤ ∑ j, angle j := Finset.sum_nonneg (fun j _ => (hangle j).le)
  apply le_of_mul_le_mul_right _ hf
  calc
    (k : ℝ) * (scoreFloor i : ℝ) ≤ (angleWeight i : ℝ) * ∑ j, angle j := hscore
    _ ≤ (49 * (scoreFloor i : ℝ)) * ∑ j, angle j := mul_le_mul_of_nonneg_right hwf hsum
    _ = (49 * ∑ j, angle j) * (scoreFloor i : ℝ) := by ring

end A398490
