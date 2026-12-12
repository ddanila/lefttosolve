import Mathlib

namespace Loro

/-- Even a tail of a chain cannot have constant spacing between successive folds.
The starting columns and upper and lower bounds on them are unnecessary here. -/
theorem variable_gaps (n x : ℕ → ℕ) (g : ℕ) (hg : 0 < g)
    (step : ∀ i, n (i+1) = n i + g)
    (law : ∀ i, x (i+1) + x i * 2^g + 3 = 4*n (i+1)) : False := by
  let a := 2^g
  have large : 2*g ≤ a := by
    unfold a
    clear step law
    induction g, hg using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; omega
  have jump (i : ℕ) : x (i+2) + x (i+1)*a = x (i+1) + x i*a + 4*g := by
    unfold a
    have hprev := law (i+1)
    rw [step (i+1)] at hprev
    have := law i
    linarith
  have drop (i : ℕ) (h : x i + 4*g < x (i+1)) :
      x (i+2) < x i ∧ x (i+2) + 4*g < x (i+3) := by
    have h1 := jump i
    have h2 := jump (i+1)
    have small : x (i+2) < x i := by
      nlinarith [show 2 ≤ a by omega]
    constructor
    · exact small
    nlinarith
  have impossible (i : ℕ) (h : x i + 4*g < x (i+1)) : False := by
    have descend (k : ℕ) : x (i+2*k) + k ≤ x i ∧ x (i+2*k) + 4*g < x (i+2*k+1) := by
      induction k with
      | zero => simpa using h
      | succ k ih =>
        have := drop _ ih.2
        rw [show i+2*(k+1) = i+2*k+2 by omega]
        rw [show i+2*k+2+1 = i+2*k+3 by omega]
        omega
    have := descend (x i+1)
    omega
  have inc (i : ℕ) : x i ≤ x (i+1) := by
    by_contra! h
    apply impossible (i+1)
    have := jump i
    nlinarith
  have strict (i : ℕ) : x i < x (i+1) := by
    by_contra! h
    have e := le_antisymm (inc i) h
    have h1 := jump i
    rw [e] at h1
    have h2 := jump (i+1)
    have h3 := inc (i+2)
    have mul := Nat.mul_le_mul_right a (show x (i+1) + 4*g ≤ x (i+2) by omega)
    rw [add_mul] at mul
    nlinarith
  have even : 2 ∣ a := dvd_pow_self 2 hg.ne'
  obtain ⟨b,hb⟩ := even
  have diff : x 1 + 2 ≤ x 2 := by
    have h0 := law 0
    have h1 := law 1
    change 2^g = 2*b at hb
    rw [hb,mul_left_comm (x _) 2] at h0 h1
    have lt : x 1 < x 2 := strict 1
    have p0 := congrArg (· % 2) h0
    have p1 := congrArg (· % 2) h1
    simp [Nat.add_mod, Nat.mul_mod] at p0 p1
    omega
  have := jump 1
  have := strict 2
  nlinarith

theorem no_constant_tail (n x : ℕ → ℕ)
    (law : ∀ i, n i < n (i+1) ∧
      x (i+1) + x i * 2^(n (i+1) - n i) + 3 = 4*n (i+1)) :
    ∀ g N : ℕ, ∃ i ≥ N, n (i+1) - n i ≠ g := by
  intro g N
  by_contra! h
  have pos := (law N).1
  have e := h N le_rfl
  apply variable_gaps (fun j => n (N+j)) (fun j => x (N+j)) g (by omega)
  · intro j
    have := h (N+j) (by omega)
    have lt := (law (N+j)).1
    rw [← Nat.add_assoc]
    omega
  · intro j
    have eq := (law (N+j)).2
    rw [h (N+j) (by omega)] at eq
    exact eq

#print axioms no_constant_tail
end Loro
