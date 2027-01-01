import OMAReductions.R_oeis_a284025_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a284025.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a284025.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @ddanila
-- H1 := ∀ t : ℕ, 326 < t → t ≤ 652 → cell 782 (t + 6) 3 2 = cell 782 t 3 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390829b1cebe3ee8f9a81f1951d33b8e78b664a4/proofs/oeis-a284027.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: @ddanila for the shared addresses and @KoaOkano for the original board method.

/-!
# Rule 782 on a diagonal strip

Pack the grid with strides 515 and 516. Sites separated by (516, -515)
share a bit. Their Manhattan distance is 1031, so only the origin can
hit the initial bit inside the diamond of radius 1030. At each step the
diamond shrinks by one. At time 1025 it has radius five and
still contains (3,2). That cell was on at time 24 and stays off for
the next 1001 times, including both sides of all required comparisons.
-/

open OMA.S_oeis_a284025

namespace Strip782

private def addr (x y : ℤ) := (532000 + 515 * x + 516 * y).toNat

-- At least two neighbours are on iff one pair is full or both pairs are nonempty.
private def tick (u a b c d : ℕ) : ℕ :=
  let l := a ||| b
  let r := c ||| d
  let two := (a &&& b) ||| (c &&& d) ||| (l &&& r)
  ((u ||| l ||| r) &&& (two ^^^ (2^1064000 - 1))) ||| (a &&& b &&& c &&& d)

private def stream : ℕ → ℕ
  | 0 => 2^532000
  | t+1 =>
    let u := stream t
    tick u (u >>> 515) (u <<< 515) (u >>> 516) (u <<< 516)

private theorem localRule : ∀ u a b c d : Bool,
    (782 : ℕ).testBit (u.toNat + 2*(a.toNat + b.toNat + c.toNat + d.toNat)) =
      (((u || (a || b) || (c || d)) &&
        (((a && b) || (c && d) || ((a || b) && (c || d))) ^^ true)) ||
        (a && b && c && d)) := by
  decide

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
private theorem accurate (t : ℕ) (x y : ℤ)
    (hu : x + y ≤ 1030 - (t : ℤ)) (hl : (t : ℤ) - 1030 ≤ x + y)
    (hv : x - y ≤ 1030 - (t : ℤ)) (hw : (t : ℤ) - 1030 ≤ x - y) :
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
    have h₀ : 516 ≤ addr x y := by unfold addr; omega
    have h₁ : addr x y < 1064000 := by unfold addr; omega
    have east : 515 + addr x y = addr (x+1) y := by unfold addr; omega
    have west : addr x y - 515 = addr (x-1) y := by clear east; unfold addr; omega
    have north : 516 + addr x y = addr x (y+1) := by clear east west; unfold addr; omega
    have south : addr x y - 516 = addr x (y-1) := by clear east west north; unfold addr; omega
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
      decide_eq_true h₁, decide_eq_true h₀, decide_eq_true (show 515 ≤ addr x y by omega),
      Bool.true_and, east, west, north, south]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 9000000 in
private theorem bits : (stream 24).testBit (addr 3 2) = true ∧
    ∀ i : Fin 1001, (stream (25+i.val)).testBit (addr 3 2) = false := by
  decide +kernel

theorem dark (t : ℕ) (lo : 25 ≤ t) (hi : t ≤ 1025) : cell 782 t 3 2 = false := by
  rw [accurate t 3 2 (by omega) (by omega) (by omega) (by omega)]
  have h := bits.2 ⟨t-25, by omega⟩
  dsimp only at h
  rwa [show 25 + (t-25) = t by omega] at h

theorem before : cell 782 24 3 2 = true := by
  rw [accurate 24 3 2 (by decide) (by decide) (by decide) (by decide)]
  exact bits.1

end Strip782

theorem OMA.solution : OMA.R_oeis_a284025_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro t hl hu
  rw [Strip782.dark (t+6) (by omega) (by omega), Strip782.dark t (by omega) (by omega)]
