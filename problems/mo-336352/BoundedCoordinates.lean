import Mathlib

namespace MO336352

/-- No positive witness with both first coordinates bounded by B works
on the progression of multiples of (4B²)!. -/
theorem no_bounded_witness {B n a b : ℕ} {c : ℤ}
    (hn : (4*B^2).factorial ∣ n) (ha : 0 < a) (hb : 0 < b)
    (haB : a ≤ B) (hbB : b ≤ B) :
    (n : ℤ)^2 ≠ c*(4*(a : ℤ)*b-a-b)-b := by
  intro eq
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
  have haBZ : (a : ℤ) ≤ B := by exact_mod_cast haB
  have hbBZ : (b : ℤ) ≤ B := by exact_mod_cast hbB
  let D : ℤ := 4*(a : ℤ)*b-a-b
  have hD : (b : ℤ) < D := by
    dsimp [D]
    nlinarith [mul_nonneg (show 0 ≤ (a : ℤ)-1 by omega)
      (show 0 ≤ 4*(b : ℤ)-1 by omega)]
  have hpos : 0 < D := by omega
  have hDle : D ≤ (4*(B : ℤ)^2) := by
    have H := mul_le_mul haBZ hbBZ (show 0 ≤ (b : ℤ) by omega)
      (show 0 ≤ (B : ℤ) by omega)
    dsimp [D]
    nlinarith
  have hcast : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hpos.le
  have hnD : D.toNat ∣ n := (Nat.dvd_factorial (by omega)
    (by exact_mod_cast (show (D.toNat : ℤ) ≤ ((4*B^2 : ℕ) : ℤ) by push_cast; omega))).trans hn
  have hnZ : D ∣ (n : ℤ) := by
    rw [← hcast]
    exact_mod_cast hnD
  have hsquare : D ∣ (n : ℤ)^2 := hnZ.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hterm : D ∣ c*D := dvd_mul_left _ _
  have hbdiv := dvd_sub hterm hsquare
  have hbEq : c*D-(n : ℤ)^2 = b := by
    change (n : ℤ)^2 = c*D-b at eq
    linarith
  rw [hbEq] at hbdiv
  exact (not_le_of_gt hD) (Int.le_of_dvd hbZ hbdiv)

#print axioms no_bounded_witness

end MO336352
