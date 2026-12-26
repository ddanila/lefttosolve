import OMAReductions.R_oeis_a379151_R2_H1_R1_H1_R1

open Finset

/-- Each paired cosine sum is the sum of the squares of the cosine and sine
row sums. Discard the cosine square after Cauchy–Schwarz across rows. -/
theorem OMA.solution : OMA.R_oeis_a379151_R2_H1_R1_H1_R1.H1 := by
  intro f n
  have h := sq_sum_le_card_mul_sum_sq (s := Icc 1 n)
    (f := fun k => ∑ j ∈ range (2 * k), Real.sin (f k j))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (Nat.cast_nonneg _))
  intro k _
  simp_rw [Real.cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul, sq]
  exact le_add_of_nonneg_left (mul_self_nonneg _)
