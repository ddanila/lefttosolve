import Mathlib

namespace Erdos99Local.HalfTurn
open Finset
noncomputable section

def det (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

def area (x y z : ℂ) : ℝ := det (y-x) (z-x)

theorem swap (x y : ℂ) : det x y = -det y x := by unfold det; ring

theorem distribute {A B : Finset ℕ} (u : ℕ → ℂ) :
    det (∑ i ∈ A, u i) (∑ j ∈ B, u j) = ∑ i ∈ A, ∑ j ∈ B, det (u i) (u j) := by
  simp only [det, Complex.re_sum,Complex.im_sum,sum_mul,mul_sum,sum_sub_distrib]
  congr 1 <;> exact sum_comm

variable (q : ℕ → ℂ) (m : ℕ)

def Ordered : Prop := ∀ i j, i < j → j < m →
  0 < det (q (i+1)-q i) (q (j+1)-q j)

theorem chords (h : Ordered q m) {a b c d : ℕ}
    (ab : a < b) (bc : b ≤ c) (cd : c < d) (dm : d ≤ m) :
    0 < det (q b - q a) (q d - q c) := by
  rw [← sum_Ico_sub q ab.le,← sum_Ico_sub q cd.le,distribute]
  apply sum_pos _ (nonempty_Ico.mpr ab)
  intro i hi
  apply sum_pos _ (nonempty_Ico.mpr cd)
  intro j hj
  rw [mem_Ico] at hi hj
  exact h i j (by omega) (by omega)

theorem first_half (h : Ordered q m) {a b c : ℕ}
    (ab : a < b) (bc : b < c) (cm : c ≤ m) : 0 < area (q a) (q b) (q c) := by
  have eq : area (q a) (q b) (q c) = det (q b-q a) (q c-q b) := by
    simp only [area,det,Complex.sub_re,Complex.sub_im]
    ring
  rw [eq]
  exact chords q m h ab le_rfl bc cm

/-- Two vertices on the first half and the antipode of any vertex
on that half form a positive triple in the displayed order. -/
theorem mixed (h : Ordered q m) (close : q m = -q 0) {a b k : ℕ}
    (ab : a < b) (bm : b < m) (km : k < m) :
    0 < area (q a) (q b) (-q k) := by
  have last := first_half q m h ab bm le_rfl
  by_cases ka : k ≤ a
  · have eq : area (q a) (q b) (-q k) = area (q a) (q b) (q m) +
        det (q k-q 0) (q b-q a) := by
      simp only [close,area,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
      ring
    rw [eq]
    apply add_pos_of_pos_of_nonneg last
    by_cases zero : k = 0
    · simp [zero,det]
    exact (chords q m h (by omega : 0 < k) ka ab bm.le).le
  have start : 0 ≤ area (q a) (q b) (q 0) := by
    by_cases zero : a = 0
    · simp [zero,area,det]
    have eq : area (q a) (q b) (q 0) = area (q 0) (q a) (q b) := by
      simp only [area,det,Complex.sub_re,Complex.sub_im]
      ring
    rw [eq]
    exact (first_half q m h (by omega : 0 < a) ab bm.le).le
  by_cases bk : b ≤ k
  · have eq : area (q a) (q b) (-q k) = area (q a) (q b) (q 0) +
        det (q b-q a) (q m-q k) := by
      simp only [close,area,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
      ring
    rw [eq]
    exact add_pos_of_nonneg_of_pos start (chords q m h ab bk km le_rfl)
  have eq : area (q a) (q b) (-q k) = area (q a) (q b) (q 0) +
      area (q a) (q b) (q m) + area (q a) (q k) (q b) := by
    simp only [close,area,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
    ring
  rw [eq]
  exact add_pos (add_pos_of_nonneg_of_pos start last)
    (first_half q m h (by omega : a < k) (by omega : k < b) bm.le)

theorem strict (h : Ordered q m) (anti : ∀ i < m, q (i+m) = -q i)
    {a b c : ℕ} (ab : a < b) (bc : b < c) (cm : c < 2*m) :
    0 < area (q a) (q b) (q c) := by
  have close : q m = -q 0 := by simpa using anti 0 (by omega)
  have back (i : ℕ) (lo : m ≤ i) (hi : i < 2*m) : q i = -q (i-m) := by
    simpa [Nat.sub_add_cancel lo] using anti (i-m) (by omega)
  by_cases low : c < m
  · exact first_half q m h ab bc low.le
  rw [back c (by omega) cm]
  by_cases mid : b < m
  · exact mixed q m h close ab mid (by omega)
  rw [back b (by omega) (by omega)]
  by_cases early : a < m
  · have eq : area (q a) (-q (b-m)) (-q (c-m)) = area (q (b-m)) (q (c-m)) (-q a) := by
      simp only [area,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
      ring
    rw [eq]
    exact mixed q m h close (by omega) (by omega) early
  rw [back a (by omega) (by omega)]
  have eq (x y z : ℂ) : area (-x) (-y) (-z) = area x y z := by
    simp only [area,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
    ring
  rw [eq]
  exact first_half q m h (by omega) (by omega) (by omega)

theorem from_crossing (a b : ℕ → ℂ) (w : ℕ → ℝ)
    (pos : ∀ i < m, 0 < w i)
    (edge : ∀ i < m, q (i+1)-q i = (w i : ℂ) * (a i-b i))
    (cross : ∀ i j, i < j → j < m →
      0 < area (a i) (a j) (b i) ∧ 0 < area (b i) (b j) (a i)) :
    Ordered q m := by
  intro i j ij jm
  have im := ij.trans jm
  obtain ⟨left,right⟩ := cross i j ij jm
  rw [edge i im,edge j jm]
  have id : det ((w i : ℂ) * (a i-b i)) ((w j : ℂ) * (a j-b j)) =
      w i * w j * (area (a i) (a j) (b i) + area (b i) (b j) (a i)) := by
    simp only [area,det,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [id]
  exact mul_pos (mul_pos (pos i im) (pos j jm)) (add_pos left right)

#print axioms strict
#print axioms from_crossing
end
end Erdos99Local.HalfTurn
