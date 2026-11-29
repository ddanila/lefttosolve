import FieldScores
import UpperBounds

namespace A398490

open scoped Real

def fieldTarget (i : Fin 8) : ℕ := if i.val = 7 then 154 else 153

/-- The verified field tables give the side-count bound once prime balance
has been proved for the block. -/
theorem field_bound_of_balance {k : ℕ} (i : Fin 8) (a b M : Fin k → ℕ)
    (angle : Fin k → ℝ)
    (hM : ∀ j, 0 < M j) (hdiv : ∀ j, M j ∣ 2 * 20119349125)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hcoprime : ∀ j, (a j).Coprime (b j))
    (hnorm : ∀ j, (a j)^2 + scoreField i*(b j)^2 = (M j)^2)
    (hangle : ∀ j, 0 < angle j) (hsum : ∑ j, angle j ≤ π)
    (hsin : ∀ j, Real.sin (angle j) = (a j : ℝ) / (M j : ℝ))
    (hbalance : ∀ e₂ e₅ e₁₇ e₁₈₁ : Fin k → ℕ,
      (∀ j, M j = 2^(e₂ j) * 5^(e₅ j) * 17^(e₁₇ j) * 181^(e₁₈₁ j)) →
      (∑ j, if angle j ≤ π / 2 then primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j)
        else -primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j)) = 0) :
    k < fieldTarget i := by
  choose e₂ e₅ e₁₇ e₁₈₁ _ _ _ _ hfactor hminor hmajor using
    (fun j => primitive_chord_scores (hM j) (hdiv j) (ha j) (hb j) (hcoprime j) (hnorm j))
  have hw : 0 ≤ angleWeight i := by fin_cases i <;> decide
  have hf : 0 < scoreFloor i := by fin_cases i <;> decide
  have hcert : (22 / 7 : ℝ) * (angleWeight i : ℝ) < (fieldTarget i : ℝ) * (scoreFloor i : ℝ) := by
    fin_cases i <;> norm_num [fieldTarget, angleWeight, scoreFloor]
  exact bound_from_integer_scores a M angle
    (fun j => primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j))
    (angleWeight i) (scoreFloor i) (fieldTarget i) hw hf hcert
    hM hangle hsum hsin (hbalance e₂ e₅ e₁₇ e₁₈₁ hfactor) hminor hmajor

end A398490
