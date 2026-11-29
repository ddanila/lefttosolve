import BalancedField
import BlockBalance

namespace A398490

open scoped Real

private def scoreRoot (i : Fin 8) (p : ℕ) : ℕ :=
  (liftedRoots (scoreField i) p 1).headD 0

set_option maxRecDepth 4096 in
private theorem scoreRoot_specs (i : Fin 8) (p : ℕ) (hp : p = 5 ∨ p = 17 ∨ p = 181) :
    p.Prime ∧ (p : ℤ) ∣ (scoreRoot i p : ℤ)^2 + scoreField i ∧
      ¬ (p : ℤ) ∣ 2 * (scoreRoot i p : ℤ) := by
  rcases hp with rfl | rfl | rfl <;> fin_cases i <;> decide

private theorem valuation_factor (p e₂ e₅ e₁₇ e₁₈₁ : ℕ) (hp : p.Prime) :
    padicValInt p (↑(2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁ : ℕ) : ℤ) =
      e₂ * padicValNat p 2 + e₅ * padicValNat p 5 +
        e₁₇ * padicValNat p 17 + e₁₈₁ * padicValNat p 181 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicValInt.of_nat, padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity)]
  simp only [padicValNat.pow]

private theorem charge_eq (i : Fin 8) (p e a b M : ℕ) (he : padicValInt p M = e) :
    signedPower (scoreField i) p e a b = valuationCharge p (scoreRoot i p) a b M := by
  have hd : (a + b * scoreRoot i p) % p = 0 ↔
      (p : ℤ) ∣ (a : ℤ) + (scoreRoot i p : ℤ) * b := by
    rw [← Nat.dvd_iff_mod_eq_zero, mul_comm (scoreRoot i p : ℤ)]
    exact_mod_cast (Iff.rfl : (p ∣ a + b * scoreRoot i p) ↔ _)
  change (if (a + b * scoreRoot i p) % p = 0 then (e : ℤ) else -(e : ℤ)) = _
  simp only [hd, valuationCharge, he]

set_option maxRecDepth 4096 in
/-- A block in a score field whose angles sum to a multiple of π/2
satisfies that field's certified side-count bound. -/
theorem certified_field_bound {k : ℕ} (i : Fin 8) (a b M : Fin k → ℕ)
    (angle : Fin k → ℝ) (quarters : ℤ)
    (hM : ∀ j, 0 < M j) (hdiv : ∀ j, M j ∣ 2 * 20119349125)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hcop : ∀ j, (a j).Coprime (b j))
    (hnorm : ∀ j, (a j)^2 + scoreField i * (b j)^2 = (M j)^2)
    (hangle : ∀ j, 0 < angle j) (hle : ∑ j, angle j ≤ π)
    (hsum : ∑ j, angle j = (quarters : ℝ) * π / 2)
    (hsin : ∀ j, Real.sin (angle j) = (a j : ℝ) / (M j : ℝ))
    (hcos : ∀ j, (M j : ℝ) * Real.cos (angle j) =
      (if angle j ≤ π / 2 then (b j : ℝ) else -(b j : ℝ)) *
        Real.sqrt (scoreField i : ℝ)) :
    k < fieldTarget i := by
  apply field_bound_of_balance i a b M angle hM hdiv ha hb hcop hnorm hangle hle hsin
  intro e₂ e₅ e₁₇ e₁₈₁ hfactor
  have hd : 0 < scoreField i := by fin_cases i <;> decide
  let oriented (p : ℕ) (j : Fin k) : ℤ :=
    if angle j ≤ π / 2 then valuationCharge p (scoreRoot i p) (a j) (b j) (M j)
    else -valuationCharge p (scoreRoot i p) (a j) (b j) (M j)
  have balance (p : ℕ) (hp : p = 5 ∨ p = 17 ∨ p = 181) :
      ∑ j, oriented p j = 0 := by
    obtain ⟨prime, root, simple⟩ := scoreRoot_specs i p hp
    exact quadrant_block_balance hd prime (scoreRoot i p) root simple a b M angle quarters
      (fun j => (hM j).ne') hcop hnorm hsum
      (fun j => by rw [mul_comm]; exact (eq_div_iff (by exact_mod_cast (hM j).ne')).mp (hsin j)) hcos
  have val₅ (j : Fin k) : padicValInt 5 (M j) = e₅ j := by
    rw [hfactor j, valuation_factor _ _ _ _ _ (by decide)]
    simp only [show padicValNat 5 2 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), show padicValNat 5 5 = 1 from padicValNat.self (by decide),
      show padicValNat 5 17 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), show padicValNat 5 181 = 0 from padicValNat.eq_zero_of_not_dvd (by decide),
      mul_zero, mul_one, zero_add, add_zero]
  have val₁₇ (j : Fin k) : padicValInt 17 (M j) = e₁₇ j := by
    rw [hfactor j, valuation_factor _ _ _ _ _ (by decide)]
    simp only [show padicValNat 17 2 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), show padicValNat 17 5 = 0 from padicValNat.eq_zero_of_not_dvd (by decide),
      show padicValNat 17 17 = 1 from padicValNat.self (by decide), show padicValNat 17 181 = 0 from padicValNat.eq_zero_of_not_dvd (by decide),
      mul_zero, mul_one, zero_add, add_zero]
  have val₁₈₁ (j : Fin k) : padicValInt 181 (M j) = e₁₈₁ j := by
    rw [hfactor j, valuation_factor _ _ _ _ _ (by decide)]
    simp only [show padicValNat 181 2 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), show padicValNat 181 5 = 0 from padicValNat.eq_zero_of_not_dvd (by decide),
      show padicValNat 181 17 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), show padicValNat 181 181 = 1 from padicValNat.self (by decide),
      mul_zero, mul_one, zero_add, add_zero]
  have combine (j : Fin k) :
      (if angle j ≤ π / 2 then primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j)
       else -primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j)) =
        weight₅ i * oriented 5 j + weight₁₇ i * oriented 17 j + weight₁₈₁ i * oriented 181 j := by
    simp only [primeCharge, charge_eq i 5 _ _ _ _ (val₅ j),
      charge_eq i 17 _ _ _ _ (val₁₇ j), charge_eq i 181 _ _ _ _ (val₁₈₁ j), oriented]
    split <;> simp_all
    ring
  simp_rw [combine, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show ∑ j, oriented 5 j = 0 from balance 5 (by decide),
    show ∑ j, oriented 17 j = 0 from balance 17 (by decide),
    show ∑ j, oriented 181 j = 0 from balance 181 (by decide)]
  simp

end A398490
