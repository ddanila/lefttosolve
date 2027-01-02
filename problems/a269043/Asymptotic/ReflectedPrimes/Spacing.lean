module

public import ReflectedPrimes.Basic

@[expose] public section

open Filter Asymptotics Finset
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace Reflected

/-! Bounds at two ranks on opposite sides of the center. -/

variable {n L R : ℕ}

namespace Window

theorem sizeR (h : Window n L R) : 4096 ≤ (R:ℝ) := by exact_mod_cast h.size

theorem span (h : Window n L R) : 8 * L ≤ n :=
  le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left L (show 8 ≤ R by have := h.size; omega)) h.low

theorem pos (h : Window n L R) : 0 < L ∧ 0 < R ∧ 0 < n := by
  have := h.size
  have := h.width
  have := h.span
  omega

theorem err (h : Window n L R) {i : ℕ} (a : n ≤ 2*i) (b : i ≤ 2*n) :
    |theta i - p i| * R^2 ≤ L := (h.bounds i a b).2.2.2.2

theorem err_small (h : Window n L R) {i : ℕ} (a : n ≤ 2*i) (b : i ≤ 2*n) :
    |theta i - p i| ≤ (L:ℝ) / 8 := by
  have hr := h.sizeR
  have hx : 8 ≤ (R:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg (theta i - p i)), h.err a b]

/-- Difference of log prime sums, sandwiched by simple bounds on each summand. -/
theorem sum_bounds (h : Window n L R) {i j : ℕ} (a : n ≤ 2*i) (b : j ≤ 2*n)
    (ij : i ≤ j) :
    ((j:ℝ)-i) * (log n / 2) ≤ theta j - theta i ∧
    theta j - theta i ≤ ((j:ℝ)-i) * (2 * log n) := by
  have := h.pos
  rw [theta_inc (by omega) ij]
  have term : ∀ t ∈ Ico i j, log n / 2 ≤ log (p (t+1)) ∧ log (p (t+1)) ≤ 2 * log n := by
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Ico.mp ht
    obtain ⟨_,_,lo,hi,_⟩ := h.bounds (t+1) (by omega) (by omega)
    exact ⟨by linarith, hi⟩
  have lo := sum_le_sum (s := Ico i j) fun t ht => (term t ht).1
  have hi := sum_le_sum (s := Ico i j) fun t ht => (term t ht).2
  simpa only [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub ij] using And.intro lo hi

/-- Two ranks separated by between L and 4L, both in the window. -/
theorem ranked (h : Window n L R) {i j : ℕ} (a : n ≤ 2*i) (b : j ≤ 2*n)
    (low : i + L ≤ j) (high : j ≤ i + 4*L) :
    (L:ℝ) * log n / 4 ≤ p j - p i ∧ p j - p i ≤ 9 * L * log n := by
  obtain ⟨lo,hi⟩ := h.sum_bounds a b (by omega)
  have hn := h.logs
  have hl : (L:ℝ) ≤ (j:ℝ)-i := by
    exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact_mod_cast low)
  have hu : (j:ℝ)-i ≤ 4 * (L:ℝ) := by
    exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast high)
  have l := mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ log n)
  have u := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ log n)
  have v := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg L)
  obtain ⟨il,iu⟩ := abs_le.mp (h.err_small a (by omega))
  obtain ⟨jl,ju⟩ := abs_le.mp (h.err_small (by omega) b)
  constructor <;> linarith

private theorem log_bracket {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y - x ≤ y * (log y - log x) ∧ x * (log y - log x) ≤ y - x := by
  have a := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have b := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at a
  rw [Real.log_div hy.ne' hx.ne'] at b
  replace a := (le_div_iff₀ hy).mp (le_sub_iff_add_le.mp a)
  replace b := (le_div_iff₀ hx).mp (le_sub_iff_add_le.mp b)
  constructor <;> linarith

theorem log_gap (h : Window n L R) {i j : ℕ} (a : n ≤ 2*i) (b : j ≤ 2*n)
    (low : i + L ≤ j) (high : j ≤ i + 4*L) :
    1 ≤ 64 * R * (log (p j) - log (p i)) ∧
    R * (log (p j) - log (p i)) ≤ 72 := by
  let d := log (p j) - log (p i)
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.log_le_log (p_pos i) (p_mono (by omega)))
  obtain ⟨lo,hi⟩ := h.ranked a b low high
  obtain ⟨l,u⟩ := log_bracket (p_pos i) (p_pos j)
  have hi' := (h.bounds j (by omega) b).2.1
  have lo' := (h.bounds i a (by omega)).1
  have nx := h.logs
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr h.pos.1
  have p0 := mul_pos hL (by linarith : 0 < log n)
  have ne : (n:ℝ) ≤ 2 * L * R := by exact_mod_cast h.high
  have nd : (L:ℝ) * R ≤ n := by exact_mod_cast h.low
  have c := mul_le_mul_of_nonneg_right ne (by linarith : 0 ≤ log n)
  have e := mul_le_mul_of_nonneg_right nd (by linarith : 0 ≤ log n)
  have v : p j ≤ 16 * L * R * log n := by linarith
  have w : (L:ℝ) * R * log n ≤ 8 * p i := by linarith
  change 1 ≤ 64 * R * d ∧ R * d ≤ 72
  constructor
  · apply le_of_mul_le_mul_left _ p0
    change p j - p i ≤ p j * d at l
    linarith [mul_le_mul_of_nonneg_right v hd]
  · apply le_of_mul_le_mul_left _ p0
    change p i * d ≤ p j - p i at u
    linarith [mul_le_mul_of_nonneg_right w hd]

end Window
end Reflected
