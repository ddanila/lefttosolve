import Mathlib

/-!
OEIS A274055. On the homogeneous relaxation from desk question #2952506.
An alternating input chosen independently at successive child indices
eventually leaves the domain of positive two-periodic index ratios.
This is a statement about the relaxation, not the Hofstadter trajectory.
-/

namespace PairedSlopes

open Filter Finset

/-- At the two input profiles F has slope a±d and G has slopes
c∓e, c±e at the preceding and the current position. -/
theorem transfer (a d c e t m : ℝ)
    (ht : (1-a)*t = d-2*e) (hm : m*(1+a+2*c+d*t) = 1) :
    let x := m*(1+t)
    let y := m*(1-t)
    y + (a+d)*x + (c-e)*(x+y) = 1 ∧
    x + (a-d)*y + (c+e)*(x+y) = 1 ∧
    (1-(1-m))*(t-4*e) = m*t-2*(2*m*e) := by
  dsimp
  constructor
  · linear_combination hm - m*ht
  constructor
  · linear_combination hm + m*ht
  ring

/-- A legal input and output force the next G slope to retain at
least c/(1+c). This does not assume that c stays near 1/4. -/
theorem lower (a d c t m : ℝ) (hc : 0 < c) (hm : 0 < m)
    (hd : |d| ≤ 1 - a) (ht : |t| ≤ 1)
    (heq : m*(1+a+2*c+d*t) = 1) :
    1/(2*m*c) ≤ 1/c+1 := by
  have hd' : d*t ≤ 1-a := by
    calc
      d*t ≤ |d*t| := le_abs_self _
      _ = |d| * |t| := abs_mul _ _
      _ ≤ |d| * 1 := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      _ ≤ 1-a := by simpa using hd
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd' hm.le]

/-- Every legal step changes t by -4*r*c, with a fixed r=e/c>0.
A reciprocal bound forces divergence of the accumulated changes. -/
theorem obstruction (t c : ℕ → ℝ) {r : ℝ} (hr : 0 < r)
    (hc : ∀ i, 0 < c i) (h0 : 1/4 ≤ c 0)
    (hrec : ∀ i, 1/c (i+1) ≤ 1/c i + 1)
    (ht : ∀ i, t (i+1) = t i - 4*r*c i) :
    ∃ i, t i < -1 := by
  have hbound (n : ℕ) : 1/c n ≤ 4 + n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero, div_le_iff₀ (hc 0)]
      linarith
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith [hrec k]
  have low (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 4 * c n := by
    have B := (div_le_iff₀ (hc n)).mp (hbound n)
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hc n).le]
  have H (n : ℕ) : t n + r * ∑ i ∈ range n, (1 / (i + 1) : ℝ) ≤ t 0 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ht, sum_range_succ]
      linarith [mul_le_mul_of_nonneg_left (low k) hr.le]
  obtain ⟨i, hi⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_gt_atTop ((t 0 + 1) / r))).exists
  refine ⟨i, ?_⟩
  have hb := (div_lt_iff₀ hr).mp hi
  linarith [H i]

/-- No orbit of this relaxed recurrence can retain both legal F slopes
and nonnegative child indices indefinitely, however small e₀ is. -/
theorem no_orbit (a d c e t : ℕ → ℝ)
    (hc : ∀ i, 0 < c i) (h0 : 1/4 ≤ c 0) (he : 0 < e 0)
    (ha : ∀ i, a i < 1) (hd : ∀ i, |d i| ≤ 1 - a i)
    (ht : ∀ i, |t i| ≤ 1)
    (hs : ∀ i, (1-a i)*t i = d i - 2*e i)
    (hm : ∀ i, (1-a (i+1))*(1+a i+2*c i+d i*t i) = 1)
    (hf : ∀ i, d (i+1) = (1-a (i+1))*t i)
    (hg : ∀ i, c (i+1) = 2*(1-a (i+1))*c i)
    (hw : ∀ i, e (i+1) = 2*(1-a (i+1))*e i) : False := by
  let r := e 0 / c 0
  have hr : 0 < r := div_pos he (hc 0)
  have hec (i : ℕ) : e i = r*c i := by
    induction i with
    | zero => exact (div_mul_cancel₀ _ (hc 0).ne').symm
    | succ k ih => rw [hw, hg, ih]; ring
  have H (i : ℕ) : 1/c (i+1) ≤ 1/c i + 1 := by
    rw [hg]
    exact lower _ _ _ _ _ (hc i) (sub_pos.mpr (ha (i+1))) (hd i) (ht i) (hm i)
  have T (i : ℕ) : t (i+1) = t i - 4*r*c i := by
    apply mul_left_cancel₀ (sub_pos.mpr (ha (i+1))).ne'
    rw [hs, hf, hw, hec i]
    ring
  obtain ⟨i, hi⟩ := obstruction t c hr hc h0 H T
  exact hi.not_ge (abs_le.mp (ht i)).1

#print axioms no_orbit
#print axioms transfer
#print axioms lower
#print axioms obstruction
end PairedSlopes
