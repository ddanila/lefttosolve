import Locked

/-! Charge overlapping input deficits to downward log variation exactly once. -/
namespace DropMass263
open Finset Real ReducedSeries263 Expansion263

noncomputable def deficit (b : ℕ → ℕ) (i : ℕ) : ℝ := max (log (A i) - log (b i)) 0

noncomputable def rise (X : ℕ → ℕ) (i : ℕ) : ℝ := log (X (i+1)) - log (X i)

noncomputable def charge (b X : ℕ → ℕ) (i : ℕ) : ℝ :=
  deficit b i + if (b i : ℝ) < A i then max (rise X i) 0 else 0

theorem step {b X : ℕ → ℕ} {i : ℕ}
    (h : Triples263.pair (b i) (b (i+1)) (X i) (X (i+1)) (X (i+2)))
    (p : 0 < b (i+1)) :
    charge b X i + deficit b i ≤ max (-rise X i) 0 + deficit b (i+1) := by
  have x : 0 < (X i : ℝ) := by exact_mod_cast h.1
  have y : 0 < (X (i+1) : ℝ) := by exact_mod_cast h.2.1
  have u : 0 < (b i : ℝ) := by exact_mod_cast (show 0 < b i by have := h.2.2.1; omega)
  have v : 0 < (b (i+1) : ℝ) := by exact_mod_cast p
  have e := Real.log_le_log (mul_pos v y) (Locked263.decrease h)
  rw [Real.log_mul v.ne' y.ne', Real.log_mul (by positivity) x.ne', Real.log_pow] at e
  norm_num at e
  unfold charge deficit rise
  rw [square,Real.log_pow]
  norm_num
  split_ifs with a
  · have l := Real.log_le_log u a.le
    rw [max_eq_left (sub_nonneg.mpr l)]
    simp only [max_def]; split <;> split <;> split <;> linarith
  · have l := Real.log_le_log (ap i) (le_of_not_gt a)
    rw [max_eq_right (sub_nonpos.mpr l)]
    simp only [add_zero]
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem account {b X : ℕ → ℕ} {n k : ℕ} (h : follows b X n k) :
    (∑ i ∈ Ico n (n+k), charge b X i) + deficit b n ≤
      (∑ i ∈ Ico n (n+k), max (-rise X i) 0) + deficit b (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih ⟨fun i a d => h.1 i a (by omega), fun i a d => h.2 i a (by omega)⟩
    have low := (h.1 (n+k+1) (by omega) le_rfl).1
    have pos : 0 < (b (n+k+1) : ℝ) := by linarith [ap (n+k+1)]
    have e := step (h.2 (n+k) (by omega) (by omega)) (by exact_mod_cast pos)
    rw [← Nat.add_assoc, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
    linarith

#print axioms step
#print axioms account
end DropMass263
