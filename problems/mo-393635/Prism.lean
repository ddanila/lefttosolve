import Mathlib

open scoped BigOperators

namespace AlgebraicSimplex.Prism

/-- The mass assigned to the lower endpoint in a barycentric interval `[a,b]`. -/
def lower (t a b : ℝ) : ℝ := min t b - min t a

/-- The complementary mass assigned to the upper endpoint. -/
def upper (t a b : ℝ) : ℝ := max t b - max t a

theorem lower_nonneg {t a b : ℝ} (h : a ≤ b) : 0 ≤ lower t a b :=
  sub_nonneg.mpr (min_le_min_left t h)

theorem upper_nonneg {t a b : ℝ} (h : a ≤ b) : 0 ≤ upper t a b :=
  sub_nonneg.mpr (max_le_max_left t h)

theorem lower_add_upper (t a b : ℝ) : lower t a b + upper t a b = b - a := by
  unfold lower upper
  linarith [min_add_max t a, min_add_max t b]

theorem lower_join (t a b c : ℝ) : lower t a b + lower t b c = lower t a c := by
  unfold lower
  ring

theorem upper_join (t a b c : ℝ) : upper t a b + upper t b c = upper t a c := by
  unfold upper
  ring

@[simp] theorem sum_lower (t : ℝ) (s : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, lower t (s i) (s (i + 1)) = lower t (s 0) (s n) := by
  induction n with
  | zero => simp [lower]
  | succ n ih => rw [Finset.sum_range_succ, ih, lower_join]

@[simp] theorem sum_upper (t : ℝ) (s : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, upper t (s i) (s (i + 1)) = upper t (s 0) (s n) := by
  induction n with
  | zero => simp [upper]
  | succ n ih => rw [Finset.sum_range_succ, ih, upper_join]

/-- Positive upper mass cannot occur before a later interval with positive lower mass. -/
theorem separated {t a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    upper t a b = 0 ∨ lower t c d = 0 := by
  by_cases hb : b ≤ t
  · exact Or.inl (by simp [upper, max_eq_left hb, max_eq_left (hab.trans hb)])
  · have hc : t ≤ c := (le_of_not_ge hb).trans hbc
    exact Or.inr (by simp [lower, min_eq_left hc, min_eq_left (hc.trans hcd)])

theorem continuous_lower : Continuous (fun x : ℝ × ℝ × ℝ => lower x.1 x.2.1 x.2.2) :=
  (continuous_fst.min continuous_snd.snd).sub (continuous_fst.min continuous_snd.fst)

theorem continuous_upper : Continuous (fun x : ℝ × ℝ × ℝ => upper x.1 x.2.1 x.2.2) :=
  (continuous_fst.max continuous_snd.snd).sub (continuous_fst.max continuous_snd.fst)

/-- Cumulative weights give consecutive intervals for the ordered vertices. -/
def cumulativeWeight (w : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, w j

theorem cumulativeWeight_mono {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) : Monotone (cumulativeWeight w) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [cumulativeWeight, Finset.sum_range_succ, le_add_iff_nonneg_right, hw]

theorem split_mass (w : ℕ → ℝ) (t : ℝ) (i : ℕ) :
    lower t (cumulativeWeight w i) (cumulativeWeight w (i + 1)) + upper t (cumulativeWeight w i) (cumulativeWeight w (i + 1)) = w i := by
  rw [lower_add_upper]
  simp [cumulativeWeight, Finset.sum_range_succ]

theorem split_marginals {w : ℕ → ℝ} {n : ℕ} (hw : cumulativeWeight w n = 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∑ i ∈ Finset.range n, lower t (cumulativeWeight w i) (cumulativeWeight w (i + 1))) = t ∧
    (∑ i ∈ Finset.range n, upper t (cumulativeWeight w i) (cumulativeWeight w (i + 1))) = 1 - t := by
  rw [sum_lower, sum_upper, hw]
  simp [cumulativeWeight, lower, upper, min_eq_left ht₁, min_eq_right ht₀,
    max_eq_right ht₁, max_eq_left ht₀]

theorem split_support {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {t : ℝ} {i j : ℕ} (h : i < j) :
    upper t (cumulativeWeight w i) (cumulativeWeight w (i + 1)) = 0 ∨
    lower t (cumulativeWeight w j) (cumulativeWeight w (j + 1)) = 0 :=
  separated (cumulativeWeight_mono hw (Nat.le_succ i)) (cumulativeWeight_mono hw h)
    (cumulativeWeight_mono hw (Nat.le_succ j))

end AlgebraicSimplex.Prism
