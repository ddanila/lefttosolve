import Mathlib

namespace MO481653

open Finset Finset.Nat Filter
open scoped Topology

private theorem choose_mul_choose_le (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a + b).choose (i + j) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun z : ℕ × ℕ => a.choose z.1 * b.choose z.2)
    (fun _ _ => Nat.zero_le _) (show (i, j) ∈ antidiagonal (i + j) by simp)

private theorem choose_add_mono {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    (a + b).choose a ≤ (c + d).choose c := by
  calc
    (a + b).choose a ≤ (a + d).choose a := Nat.choose_le_choose _ (by omega)
    _ = (a + d).choose d := Nat.choose_symm_add
    _ ≤ (c + d).choose d := Nat.choose_le_choose _ (by omega)
    _ = _ := Nat.choose_symm_add.symm

/-- Here `a` and `b` are half the numbers of stubs on the two sides of the cut. -/
theorem cut_ratio_le {a b s t : ℕ} (ha : 2 * s ≤ a) (hb : 2 * t ≤ b) :
    ((a + b).choose a : ℝ) / ((2 * (a + b)).choose (2 * a) : ℝ) ≤
      (((s + t).choose s : ℝ) ^ 2)⁻¹ := by
  have hp : 0 < ((a + b).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : a ≤ a + b)
  have hq : 0 < ((2 * (a + b)).choose (2 * a) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * a ≤ 2 * (a + b))
  have hr : 0 < ((s + t).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s ≤ s + t)
  have h₁ := choose_mul_choose_le (a + b) (a + b) a a
  have h₁' : ((a + b).choose a : ℝ) ^ 2 ≤ ((2 * (a + b)).choose (2 * a) : ℝ) := by
    rw [sq, two_mul (a + b), two_mul a]
    exact_mod_cast h₁
  have h₂ := choose_mul_choose_le (s + t) (s + t) s s
  have h₂' : ((s + t).choose s : ℝ) ^ 2 ≤ ((a + b).choose a : ℝ) := by
    rw [sq]
    exact_mod_cast h₂.trans (by
      simpa only [two_mul, add_add_add_comm] using choose_add_mono ha hb)
  calc
    _ ≤ ((a + b).choose a : ℝ) / (((a + b).choose a : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left hp.le (by positivity) h₁'
    _ = ((a + b).choose a : ℝ)⁻¹ := by field_simp
    _ ≤ _ := inv_anti₀ (by positivity) h₂'

private theorem choose_mono_to_middle {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ n / 2) :
    n.choose i ≤ n.choose j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

noncomputable def cutUnionBound (n : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 (n / 2), (n.choose s : ℝ)⁻¹

theorem cutUnionBound_le {n : ℕ} (hn : 2 ≤ n) : cutUnionBound n ≤ 5 / (n : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hn1 : 0 < (n - 1 : ℝ) := by exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hc : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hsets : Icc 1 (n / 2) = insert 1 (Icc 2 (n / 2)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hcard : (Icc 2 (n / 2)).card ≤ n := by simp; omega
  have htwo : (n.choose 2 : ℝ) = (n : ℝ) * (n - 1) / 2 := by
    have h : n.choose 2 * 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)]
    have hr : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hr
    linarith
  rw [cutUnionBound, hsets, sum_insert (by simp), Nat.choose_one_right]
  calc
    _ ≤ (n : ℝ)⁻¹ + ∑ _s ∈ Icc 2 (n / 2), (n.choose 2 : ℝ)⁻¹ := by
      apply add_le_add_right
      apply sum_le_sum
      intro s hs
      have hh : (n.choose 2 : ℝ) ≤ (n.choose s : ℝ) := by
        exact_mod_cast choose_mono_to_middle (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
      exact inv_anti₀ hc hh
    _ ≤ (n : ℝ)⁻¹ + (n : ℝ) * (n.choose 2 : ℝ)⁻¹ := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
    _ ≤ _ := by
      rw [htwo]
      field_simp [hn0.ne', hn1.ne']
      linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]

theorem cutUnionBound_tendsto : Tendsto cutUnionBound atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 5 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (5 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => by positivity
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact cutUnionBound_le hn

end MO481653
