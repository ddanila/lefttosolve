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

private theorem no_linear_witness {D n r x : ℤ} (hn : D ∣ n) (hr : 0 < r)
    (hlt : r < D) : n^2 ≠ D*x-r := by
  intro eq
  have hsquare : D ∣ n^2 := hn.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hrdiv := dvd_sub (dvd_mul_right D x) hsquare
  have heq : D*x-n^2 = r := by linarith
  rw [heq] at hrdiv
  exact (not_le_of_gt hlt) (Int.le_of_dvd hr hrdiv)

/-- A fixed positive pair a,c is excluded on multiples of its coefficient in b. -/
theorem no_fixed_ac {n a b c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hn : (4*a*c-c-1) ∣ n) : n^2 ≠ c*(4*a*b-a-b)-b := by
  have hr : 0 < a*c := mul_pos ha hc
  have hlt : a*c < 4*a*c-c-1 := by
    nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ 3*c by omega)]
  intro eq
  apply no_linear_witness (x := b) hn hr hlt
  linear_combination eq

/-- A fixed positive pair b,c is excluded on multiples of its coefficient in a. -/
theorem no_fixed_bc {n a b c : ℤ} (hb : 0 < b) (hc : 0 < c)
    (hn : (4*b*c-c) ∣ n) : n^2 ≠ c*(4*a*b-a-b)-b := by
  have hr : 0 < b*c+b := by positivity
  have hlt : b*c+b < 4*b*c-c := by
    nlinarith [mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ 3*c-1 by omega)]
  intro eq
  apply no_linear_witness (x := a) hn hr hlt
  linear_combination eq

#print axioms no_bounded_witness
#print axioms no_fixed_ac
#print axioms no_fixed_bc

end MO336352
