import HankelOrbit

/-! The centered signed error and nested row divisors of a seed. -/
namespace SignedSeed263
open Triples263

def err (x y : ℕ) : ℤ := (y:ℤ)-x

variable {b c x y z : ℕ}

theorem signed (h : pair b c x y z) :
    (b:ℤ)^2 * err x y - err y z = ((b:ℤ)^2-b+1-c)*y := by
  have e : ((b:ℤ)+c)*y = (b:ℤ)^2*x+z := by exact_mod_cast h.2.2.2.2.2
  unfold err
  linear_combination e

theorem centered (h : pair b c x y z) (lo : 7*y ≤ 8*z) (hi : 8*z ≤ 9*y)
    (r : ℤ) (small : 2*|r| < (y:ℤ)) (m : r ≡ (b:ℤ)^2*err x y [ZMOD y]) :
    r = err y z := by
  have eq : err y z ≡ (b:ℤ)^2*err x y [ZMOD y] := by
    rw [Int.modEq_iff_dvd, signed h]
    exact dvd_mul_left _ _
  have d := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (m.trans eq.symm))
  by_contra ne
  have p := Nat.le_of_dvd (show 0 < (err y z-r).natAbs by omega) d
  unfold err at *
  have := neg_le_abs r
  have := le_abs_self r
  omega

theorem row (h : pair b c x y z) : Nat.gcd x y ∣ z := by
  apply (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) (b^2))).mp
  rw [← h.2.2.2.2.2]
  exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) _

theorem nested (h : pair b c x y z) : Nat.gcd x y ∣ Nat.gcd y z :=
  Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (row h)

#print axioms signed
#print axioms centered
#print axioms row
#print axioms nested
end SignedSeed263
