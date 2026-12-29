import Mathlib

/-!
Comparison with Pierre Dusart, arXiv:1002.0442, Proposition 6.8, p. 8.
The proposition and the prime certificates are inputs here.
The interval computation is checked independently in check_intervals.py.
-/

namespace A088104Check

def Interval (x : ℝ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * Real.log x ^ 2))

/-- The reduction by @Interne52105110, after the initial interval. -/
def H2 : Prop :=
  ∀ x : ℝ, 440000 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * Real.log x ^ 2))

theorem fromDusart (h : ∀ x : ℝ, 396738 ≤ x → Interval x) : H2 := by
  intro x hx
  exact h x (by linarith)

/-- Integer certificates apply throughout the half-open real interval [a,p). -/
theorem gap {a p : ℕ} {u x : ℝ}
    (hp : p.Prime) (ha : 1 < a) (left : (a : ℝ) ≤ x) (right : x < p)
    (log_upper : (p : ℝ) < Real.exp u)
    (check : ((p : ℝ) - a) * (25 * u ^ 2) ≤ a) : Interval x := by
  have xpos : 1 < x := lt_of_lt_of_le (by exact_mod_cast ha) left
  have hlog := Real.log_pos xpos
  have hu : Real.log x < u := (Real.log_lt_iff_lt_exp (by linarith)).mpr (right.trans log_upper)
  have hsq : Real.log x ^ 2 ≤ u ^ 2 := by nlinarith
  have hstep : ((p : ℝ) - x) * (25 * Real.log x ^ 2) ≤ x :=
    calc
      _ ≤ ((p : ℝ) - a) * (25 * u ^ 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      _ ≤ x := check.trans left
  refine ⟨p, hp, right, ?_⟩
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one, ← sub_le_iff_le_add']
  exact (le_div_iff₀ (by positivity)).mpr hstep

theorem joinAtCutoff
    (finite : ∀ x : ℝ, 440000 ≤ x → x < 3800000 → Interval x)
    (tail : ∀ x : ℝ, 3800000 ≤ x → Interval x) : H2 := by
  intro x hx
  rcases lt_or_ge x 3800000 with ha | hb
  · exact finite x hx ha
  · exact tail x hb

end A088104Check

#print axioms A088104Check.fromDusart
#print axioms A088104Check.gap
#print axioms A088104Check.joinAtCutoff
