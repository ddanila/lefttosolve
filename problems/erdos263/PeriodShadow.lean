import Locked

/-! A finite escape threshold for the normalized centered recurrence. -/
namespace PeriodShadow263

theorem grow {q r E : ℝ} (low : 7/10 ≤ q) (err : |r-q^2| ≤ E)
    (large : 8*E ≤ |q-1|) : 3/2*|q-1| ≤ |r-1| := by
  have t := abs_add_le (r-1) (-(r-q^2))
  rw [abs_neg,show r-1 + -(r-q^2) = (q-1)*(q+1) by ring,abs_mul,
    abs_of_pos (show 0 < q+1 by linarith)] at t
  nlinarith [abs_nonneg (q-1),mul_le_mul_of_nonneg_left low (abs_nonneg (q-1))]

theorem shadow (q : ℕ → ℝ) (k : ℕ) {E : ℝ}
    (low : ∀ i < k, 7/10 ≤ q i) (err : ∀ i < k, |q (i+1)-q i^2| ≤ E)
    (endpt : |q k-1| ≤ 1) (long : 1 < (3/2:ℝ)^k*(8*E)) :
    |q 0-1| < 8*E := by
  by_contra! h
  have bound (i : ℕ) (ik : i ≤ k) :
      8*E ≤ |q i-1| ∧ (3/2:ℝ)^i*(8*E) ≤ |q i-1| := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have s := grow (low i ik) (err i ik) a
      rw [pow_succ']
      constructor
      · linarith [abs_nonneg (q i-1)]
      · linarith
  exact long.not_ge ((bound k le_rfl).2.trans endpt)

#print axioms grow
#print axioms shadow
end PeriodShadow263
