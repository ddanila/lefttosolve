import Mathlib

namespace CyclicHanoi

/-- Order-five recurrence with the first eligible index written as a shift. -/
def Recurs (a : ℕ → ℤ) : Prop :=
  ∀ n ≥ 7, a (n+5) = a (n+4) + a (n+3) + a (n+2) - 2*a n

/-- Once three consecutive two-step differences are nonnegative,
the cubic recurrence keeps all subsequent differences nonnegative. -/
theorem propagate {g : ℕ → ℤ} {k : ℕ}
    (base : ∀ i < 3, g (k+i) ≤ g (k+i+2))
    (rec : ∀ j ≥ k, g (j+5) = g (j+4) + g (j+3) + g (j+2) - 2*g j) :
    ∀ i, g (k+i) ≤ g (k+i+2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < 3
    · exact base i small
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ i)
    rw [add_comm 3 j, ← add_assoc]
    have h₀ := ih j (by omega)
    have h₂ := ih (j+2) (by omega)
    rw [← add_assoc] at h₂
    have := rec (k+j) (by omega)
    change g (k+j+2) ≤ g (k+j+4) at h₂
    change g (k+j+3) ≤ g (k+j+5)
    omega

/-- The twelve inequalities checked on each projection imply every scale. -/
theorem slack (a b : ℕ → ℤ) (m : ℤ) (ha : Recurs a) (hb : Recurs b)
    (base : ∀ i < 8, a (i+1) ≤ m + b i)
    (delta : ∀ i < 4, a (i+9) - a (i+7) ≤ b (i+8) - b (i+6)) :
    ∀ i, a (i+1) ≤ m + b i := by
  let g := fun i => m + b i - a (i+1)
  have step : ∀ i, g (6+i) ≤ g (6+i+2) := by
    have three : ∀ i < 3, g (7+i) ≤ g (7+i+2) := by
      intro i hi
      have := delta (i+1) (by omega)
      simp only [g, add_comm 7 i]
      change a (i+10) - a (i+8) ≤ b (i+9) - b (i+7) at this
      change m+b (i+7)-a (i+8) ≤ m+b (i+9)-a (i+10)
      omega
    have hrec : Recurs g := by
      intro j hj
      have hf := ha (j+1) (by omega)
      have := hb j hj
      unfold g
      simp only [add_assoc] at hf ⊢
      norm_num at hf ⊢
      omega
    rintro (_|i)
    · have := delta 0 (by decide)
      unfold g
      norm_num at this ⊢
      omega
    · rw [show 6+i.succ = 7+i by omega]
      exact propagate three hrec i
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < 8
    · exact base i h
    have := ih (i-2) (by omega)
    have hstep := step (i-8)
    rw [show 6+(i-8) = i-2 by omega, show i-2+2 = i by omega] at hstep
    unfold g at hstep
    omega

/-- Extend the five integer comparisons used in the ratio test. -/
theorem ratio (a b : ℕ → ℤ) (ha : Recurs a) (hb : Recurs b)
    (base : ∀ i < 2, 963*a (16+i) ≤ 1000*b (16+i))
    (delta : ∀ i < 3, 963*(a (14+i+2)-a (14+i)) ≤ 1000*(b (14+i+2)-b (14+i))) :
    ∀ n ≥ 16, 963*a n ≤ 1000*b n := by
  let g := fun j => 1000*b j - 963*a j
  have cmp : ∀ i < 3, g (14+i) ≤ g (14+i+2) := by
    intro i hi
    unfold g
    linarith only [delta i hi]
  have hrec : ∀ j ≥ 14, g (j+5) = g (j+4) + g (j+3) + g (j+2) - 2*g j := by
    intro j hj
    unfold g
    rw [ha j (by omega), hb j (by omega)]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n < 18
    · simpa only [show 16+(n-16) = n by omega] using base (n-16) (by omega)
    have p := propagate cmp hrec (n-16)
    rw [show 14+(n-16) = n-2 by omega, show n-2+2 = n by omega] at p
    unfold g at p
    have := ih (n-2) (by omega) (by omega)
    omega

#print axioms slack
#print axioms ratio
end CyclicHanoi
