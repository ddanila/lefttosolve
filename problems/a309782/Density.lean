import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A309782. A conditional lower bound for the continuous decimal-block
count in README.md. The hypotheses on support sizes come from the separate
finite search. This file does not formalize that search or the passage to
an orbit. -/
namespace A309782

def blocks (u : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => blocks u n + u n

/-- Starting with a covered digit and having no two adjacent omissions
ensures half coverage up to every integer boundary. -/
theorem whole (u : ℕ → ℚ) (first : u 0 = 1) (n : ℕ)
    (pairs : ∀ i, i+1 < n → 1 ≤ u i + u (i+1)) :
    (n : ℚ)/2 ≤ blocks u n := by
  match n with
  | 0 => simp [blocks]
  | 1 => simp [blocks, first]; norm_num
  | j+2 =>
    have prev := whole u first j (fun i hi => pairs i (by omega))
    rw [blocks, blocks]
    push_cast
    linarith [pairs j (by omega)]

/-- Interpolate within the final block. -/
theorem partialBlock (u : ℕ → ℚ) (first : u 0 = 1) (n : ℕ)
    (pairs : ∀ i, i < n → 1 ≤ u i + u (i+1))
    (t : ℚ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ((n : ℚ)+t)/2 ≤ blocks u n + t*u n := by
  have left := whole u first n (fun i h => pairs i (by omega))
  have right := whole u first (n+1) (fun i h => pairs i (by omega))
  rw [blocks] at right
  push_cast at right
  linarith [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left right lo]

/-- If 1 is absent, h two-digit prefixes cover at least the excess over
the leftmost gap of length (9-h)/10. The count is in units of B. -/
theorem firstBlock {r h x y : ℚ} (six : 6 ≤ r) (size : 12 ≤ r+h)
    (earlier : (r+h/10)/9 ≤ y)
    (within : (r+h/10)/9 + x - 19/10 + h/10 ≤ y) :
    x/2 ≤ y := by
  linarith

/-- After the initial block, pair consecutive one-digit blocks starting
at a covered block. Their contribution is at least half the distance.
The worst starting ratio occurs at 3 when 1 and 2 are both missing. -/
theorem later {x y : ℚ} (hx : 3 ≤ x) (count : 13/9 + (x-3)/2 ≤ y) :
    13/27*x ≤ y := by
  linarith

/-- When 1 occurs, the six covered one-digit blocks of each earlier
decade suffice for a lower bound of one half throughout the decade. -/
theorem includesOne {x y : ℚ} (count : 6/9 + (x-1)/2 ≤ y) : x/2 ≤ y := by
  linarith

end A309782
