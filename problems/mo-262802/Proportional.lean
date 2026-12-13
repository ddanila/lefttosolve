import Mathlib

namespace MO262802

/-- In a proportional solution, c cannot exceed twice b. -/
theorem proportional_bound {x z b c : ℕ} (hx : 1 < x) (hxz : x < z)
    (hb : 0 < b) (hd : x ∣ z) (eq : x^(b+c) + (x+z)^b = z^c) :
    c ≤ 2*b := by
  by_contra! h
  obtain ⟨t, rfl⟩ := hd
  have ht : 1 < t := by
    by_contra! ht
    exact hxz.not_ge ((Nat.mul_le_mul_left x ht).trans (by simp))
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show b ≤ c by omega)
  have he' : b < e := by omega
  have hx0 : 0 < x := by omega
  have scaled : x^c + (1+t)^b = x^e * t^c := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hx0 b)
    rw [Nat.mul_add, ← pow_add, ← mul_pow, Nat.mul_add, mul_one, eq, mul_pow,
        ← mul_assoc, ← pow_add, ← he]
  have dvd : x^e ∣ (1+t)^b := by
    have d : x^e ∣ x^c := pow_dvd_pow x (by omega)
    exact (Nat.dvd_add_right d).mp (scaled.symm ▸ dvd_mul_right _ _)
  have hxt : x ≤ t := by
    have hh := (Nat.pow_lt_pow_right hx he').trans_le (Nat.le_of_dvd (by positivity) dvd)
    by_contra! hxt
    exact hh.not_ge (Nat.pow_le_pow_left (by omega) b)
  have hsmall : (1+t)^b < t^c := calc
    _ ≤ (t^2)^b := Nat.pow_le_pow_left (by nlinarith) b
    _ < t^c := by rw [← pow_mul]; exact Nat.pow_lt_pow_right ht h
  have big : 2 ≤ x^e :=
    (one_lt_pow₀ hx (by omega))
  have := Nat.mul_le_mul_right (t^c) big
  have := Nat.pow_le_pow_left hxt c
  omega

/-- With the gap and b=1 conditions from H2, proportional solutions
    must lie strictly between b and twice b. -/
theorem proportional_tail {x z b c : ℕ} (hx : 0 < x) (hxz : x < z)
    (hb : 0 < b) (nc : ¬ x.Coprime z) (hd : x ∣ z)
    (gap : c-b < c / Nat.gcd b c) (one : b = 1 → ¬ x ∣ z)
    (eq : x^(b+c) + (x+z)^b = z^c) : c < 2*b := by
  have hx' : 1 < x := by
    by_contra! h
    obtain rfl : x = 1 := by omega
    exact nc (by simp)
  have bound := proportional_bound hx' hxz hb hd eq
  have b2 : 2 ≤ b := by
    have : b ≠ 1 := fun h => one h hd
    omega
  by_contra! h
  obtain rfl : c = 2*b := by omega
  rw [Nat.gcd_eq_left (dvd_mul_left b 2), Nat.mul_div_cancel _ hb] at gap
  omega

end MO262802
