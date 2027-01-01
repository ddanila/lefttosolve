import OMAReductions.R_oeis_a284027_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a284027.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a284027.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @ddanila
-- H1 := ∀ t : ℕ, 326 < t → t ≤ 652 → cell 782 (t + 6) 2 1 = cell 782 t 2 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/141f8d2a4082ca9e63d729975616076c31384d72/proofs/oeis-a284027.R2.H1.R1.H2.R1.H2.R1.H1.lean
-- Credit: @KoaOkano for the rectangular board argument in the preceding window.

/-!
# Rule 782 on a diagonal strip

Pack the grid with strides 331 and 332. Sites separated by (332, -331)
share a bit. Their Manhattan distance is 663, so only the origin can
hit the initial bit inside the diamond of radius 661. At each step the
diamond shrinks by one. This leaves radius three at time 658, just
enough for (2,1). The certificate tests every time from 19 through 658.
-/

open OMA.S_oeis_a284027

namespace Diagonal782

private def addr (x y : ℤ) := (220000 + 331 * x + 332 * y).toNat

-- At least two neighbours are on iff one pair is full or both pairs are nonempty.
private def tick (u a b c d : ℕ) : ℕ :=
  let l := a ||| b
  let r := c ||| d
  let two := (a &&& b) ||| (c &&& d) ||| (l &&& r)
  ((u ||| l ||| r) &&& (two ^^^ (2^440000 - 1))) ||| (a &&& b &&& c &&& d)

private def stream : ℕ → ℕ
  | 0 => 2^220000
  | t+1 =>
    let u := stream t
    tick u (u >>> 331) (u <<< 331) (u >>> 332) (u <<< 332)

private theorem localRule : ∀ u a b c d : Bool,
    (782 : ℕ).testBit (u.toNat + 2*(a.toNat + b.toNat + c.toNat + d.toNat)) =
      (((u || (a || b) || (c || d)) &&
        (((a && b) || (c && d) || ((a || b) && (c || d))) ^^ true)) ||
        (a && b && c && d)) := by
  decide

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
private theorem accurate (t : ℕ) (x y : ℤ)
    (hu : x + y ≤ 661 - (t : ℤ)) (hl : (t : ℤ) - 661 ≤ x + y)
    (hv : x - y ≤ 661 - (t : ℤ)) (hw : (t : ℤ) - 661 ≤ x - y) :
    cell 782 t x y = (stream t).testBit (addr x y) := by
  induction t generalizing x y with
  | zero =>
    rw [cell, stream, Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    unfold addr
    constructor
    · rintro ⟨rfl, rfl⟩
      decide
    · intro he
      have hs : x + y = 0 := by omega
      omega
  | succ t ih =>
    have h₀ : 332 ≤ addr x y := by unfold addr; omega
    have h₁ : addr x y < 440000 := by unfold addr; omega
    have east : 331 + addr x y = addr (x+1) y := by unfold addr; omega
    have west : addr x y - 331 = addr (x-1) y := by clear east; unfold addr; omega
    have north : 332 + addr x y = addr x (y+1) := by clear east west; unfold addr; omega
    have south : addr x y - 332 = addr x (y-1) := by clear east west north; unfold addr; omega
    rw [cell, stream]
    dsimp only
    have adj (i j : ℤ) (u : x-1 ≤ i ∧ i ≤ x+1) (v : y-1 ≤ j ∧ j ≤ y+1)
        (axis : i=x ∨ j=y) : cell 782 t i j = (stream t).testBit (addr i j) := by
      clear east west north south h₀ h₁
      apply ih <;> omega
    rw [localRule, adj x y (by omega) (by omega) (by simp),
      adj (x+1) y (by omega) (by omega) (by simp),
      adj (x-1) y (by omega) (by omega) (by simp),
      adj x (y+1) (by omega) (by omega) (by simp),
      adj x (y-1) (by omega) (by omega) (by simp)]
    simp only [tick, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true h₁, decide_eq_true h₀, decide_eq_true (show 331 ≤ addr x y by omega),
      Bool.true_and, east, west, north, south]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem litBits : ∀ i : Fin 640,
    (stream (19+i.val)).testBit (addr 2 1) = true := by
  decide +kernel

theorem lit (t : ℕ) (lo : 19 ≤ t) (hi : t ≤ 658) : cell 782 t 2 1 = true := by
  rw [accurate t 2 1 (by omega) (by omega) (by omega) (by omega)]
  have h := litBits ⟨t-19, by omega⟩
  dsimp only at h
  rwa [show 19 + (t-19) = t by omega] at h

end Diagonal782

theorem OMA.solution : OMA.R_oeis_a284027_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro t hl hu
  rw [Diagonal782.lit (t+6) (by omega) (by omega), Diagonal782.lit t (by omega) (by omega)]
