import OMAReductions.R_oeis_a161847_R1_H1_R1

-- Step oeis-a161847.R1.H1.R1.H4: hypothesis H4 of reduction oeis-a161847.R1.H1.R1
-- Credit: @ddanila
-- H4 := ∀ x y : ℕ, 2 ≤ x → x ≤ y →     let d := (Nat.count Nat.Prime y : ℝ) - Nat.count Nat.Prime x     let w := theta ((y : ℝ) - 1) - theta ((x : ℝ) - 1)     d * Real.log x ≤ w ∧ w ≤ d * Real.log y

-- Source: https://github.com/ddanila/lefttosolve/blob/0c9af536943534f96babc8c0afdddecb2ec66b74/problems/a269043/Asymptotic/ReflectedPrimes/Basic.lean
-- As for theta_inc there, take the difference before estimating the sum.
-- Here use arbitrary integer endpoints, shifted to realize [x,y).

namespace HalfOpen
open Finset Chebyshev Real

private theorem below {z : ℕ} (hz : 1 ≤ z) :
    theta ((z : ℝ) - 1) = ∑ p ∈ z.primesBelow, log p := by
  rw [Nat.primesBelow_eq_primesLE_sub_one, ← theta_eq_sum_primesLE_log,
    Nat.cast_sub hz, Nat.cast_one]

/-- Bracket the increment, including both equality cases, even for x = 1. -/
theorem sharp (x y : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    let d := (Nat.count Nat.Prime y : ℝ) - Nat.count Nat.Prime x
    let w := theta ((y : ℝ) - 1) - theta ((x : ℝ) - 1)
    (d * log x ≤ w ∧ w ≤ d * log y) ∧
    (d * log x = w ↔ ∀ p : ℕ, x < p → p < y → ¬ p.Prime) ∧
    (w = d * log y ↔ ∀ p : ℕ, x ≤ p → p < y → ¬ p.Prime) := by
  intro d w
  let s := y.primesBelow \ x.primesBelow
  have sub : x.primesBelow ⊆ y.primesBelow := Nat.primesBelow_mono hxy
  have mem (p : ℕ) : p ∈ s ↔ x ≤ p ∧ p < y ∧ p.Prime := by
    simp only [s, mem_sdiff, Nat.mem_primesBelow]
    grind
  have sumEq : w = ∑ p ∈ s, log p := by
    dsimp [w]
    rw [below (hx.trans hxy), below hx]
    exact (sum_sdiff_eq_sub sub).symm
  have cardEq : d = (#s : ℝ) := by
    dsimp [s, d]
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub),
      Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_card_eq_primeCounting']
    rfl
  have constant (z : ℕ) : d * log z = ∑ _p ∈ s, log z := by
    rw [sum_const, nsmul_eq_mul, cardEq]
  have x0 : 0 < (x : ℝ) := by exact_mod_cast hx
  have lower (p : ℕ) (hp : p ∈ s) : log x ≤ log p :=
    log_le_log x0 (by exact_mod_cast ((mem p).mp hp).1)
  have strict (p : ℕ) (hp : p ∈ s) : log p < log y := by
    obtain ⟨_,lt,pr⟩ := (mem p).mp hp
    exact log_lt_log (by exact_mod_cast pr.pos) (by exact_mod_cast lt)
  have upper (p : ℕ) (hp : p ∈ s) := (strict p hp).le
  rw [constant x, constant y, sumEq,
    sum_eq_sum_iff_of_le lower, sum_eq_sum_iff_of_le upper]
  refine ⟨⟨sum_le_sum lower, sum_le_sum upper⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · intro h p xp py pr
    exact (log_lt_log x0 (by exact_mod_cast xp : (x : ℝ) < p)).ne
      (h p ((mem p).mpr ⟨xp.le,py,pr⟩))
  · intro h p hp
    obtain ⟨xp,py,pr⟩ := (mem p).mp hp
    have := xp.eq_or_lt.resolve_right (fun k => h p k py pr)
    rw [this]
  · intro h p xp py pr
    have hp := (mem p).mpr ⟨xp,py,pr⟩
    exact (strict p hp).ne (h p hp)
  · intro h p hp
    obtain ⟨xp,py,pr⟩ := (mem p).mp hp
    exact False.elim (h p xp py pr)

theorem left {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (p : ℕ)
    (xp : x < p) (py : p < y) (pr : p.Prime) :
    ((Nat.count Nat.Prime y : ℝ) - Nat.count Nat.Prime x) * log x <
      theta ((y : ℝ)-1) - theta ((x : ℝ)-1) := by
  have h := sharp x y hx hxy
  exact lt_of_le_of_ne h.1.1 fun e => h.2.1.mp e p xp py pr

end HalfOpen

theorem OMA.solution : OMA.R_oeis_a161847_R1_H1_R1.H4 := by
  intro x y hx hxy
  exact (HalfOpen.sharp x y (by omega) hxy).1
