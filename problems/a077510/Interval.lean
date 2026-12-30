import Mathlib

/-!
OEIS A077510, R2.H2.R1.H2.R1.H2.
Compare Pierre Dusart, arXiv:1002.0442, Proposition 6.8 on page 8.
The analytic estimate and the finite interval certificates are external inputs.
-/

namespace A077510Interval

def H2 : Prop :=
  ∀ k : ℕ, 794076 < k → ∃ q : ℕ, q.Prime ∧ k < q ∧ (q : ℝ) ≤ (k : ℝ) * (1 + 1 / (25 * (Real.log (k : ℝ)) ^ 2))

def Interval (x : ℝ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x * (1 + 1 / (25 * Real.log x ^ 2))

theorem fromDusart (h : ∀ x : ℝ, 396738 ≤ x → Interval x) : H2 := by
  intro k hk
  have h0 : 396738 ≤ k := by omega
  obtain ⟨q, hp, hq, hu⟩ := h k (by exact_mod_cast h0)
  exact ⟨q, hp, by exact_mod_cast hq, hu⟩

/-- The scan is half-open so the next interval covers its predecessor's prime endpoint. -/
theorem joinAtCutoff
    (finite : ∀ x : ℝ, 794077 ≤ x → x < 3800021 → Interval x)
    (tail : ∀ x : ℝ, 3800000 ≤ x → Interval x) : H2 := by
  intro k hk
  have h0 : 794077 ≤ k := by omega
  have hi : Interval k := by
    rcases lt_or_ge (k : ℝ) 3800021 with h | h
    · exact finite k (by exact_mod_cast h0) h
    · exact tail k (by linarith)
  obtain ⟨q, hp, hq, hu⟩ := hi
  exact ⟨q, hp, by exact_mod_cast hq, hu⟩

theorem first : Nat.Prime 794089 ∧ 794077 < (794089 : ℕ) ∧
    (794089 - 794077 : ℕ) * 25 * 14 ^ 2 ≤ 794077 := by
  refine ⟨?_, by decide, by decide⟩
  norm_num

end A077510Interval

#print axioms A077510Interval.fromDusart
#print axioms A077510Interval.joinAtCutoff
#print axioms A077510Interval.first
