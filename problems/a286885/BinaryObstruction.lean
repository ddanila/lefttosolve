import Mathlib

namespace A286885

/-- At a prime congruent to two modulo three, the binary form has no nonzero zero. -/
theorem binary_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hmod : p % 3 = 2)
    {x y : ZMod p} (h : x^2 + 3*y^2 = 0) : x = 0 ∧ y = 0 := by
  have two : (2 : ZMod p) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have three : (3 : ZMod p) ≠ 0 := by
    change (↑(3 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  by_cases hy : y = 0
  · have hx : x^2 = 0 := by simpa [hy] using h
    exact ⟨eq_zero_of_pow_eq_zero hx, hy⟩
  · exfalso
    let u := (x-y)/(2*y)
    have hu : u*(2*y) = x-y := div_mul_cancel₀ _ (mul_ne_zero two hy)
    have hs : (u^2+u+1)*(2*y)^2 = 0 := by
      calc
        _ = (u*(2*y))^2 + (u*(2*y))*(2*y) + (2*y)^2 := by ring
        _ = x^2 + 3*y^2 := by rw [hu]; ring
        _ = 0 := h
    have huq := (mul_eq_zero.mp hs).resolve_right (pow_ne_zero _ (mul_ne_zero two hy))
    have hu1 : u ≠ 1 := by
      intro eq
      rw [eq] at huq
      apply three
      linear_combination huq
    have hcube : u^3 = 1 := by linear_combination (u-1)*huq
    have hnz : u ≠ 0 := by
      intro eq
      simp [eq] at hcube
    have hord := orderOf_dvd_iff_pow_eq_one.mpr hcube
    have hpord := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hnz)
    have one : orderOf u = 1 := by
      have hcases := (Nat.dvd_prime Nat.prime_three).mp hord
      rcases hcases with h1 | h3
      · exact h1
      · rw [h3] at hpord
        omega
    exact hu1 (orderOf_eq_one_iff.mp one)

/-- A prime congruent to two modulo three divides a value of the binary form
only if its square also divides that value. -/
theorem square_dvd_binary {p x y : ℕ} (hprime : p.Prime) (hp : 3 < p)
    (hmod : p % 3 = 2) (h : p ∣ x^2 + 3*y^2) : p^2 ∣ x^2 + 3*y^2 := by
  let : Fact p.Prime := ⟨hprime⟩
  have haz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at haz
  obtain ⟨hx, hy⟩ := binary_zero hp hmod haz
  have hpx := (ZMod.natCast_eq_zero_iff x p).mp hx
  have hpy := (ZMod.natCast_eq_zero_iff y p).mp hy
  exact dvd_add (pow_dvd_pow_of_dvd hpx 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpy 2) 3)

#print axioms square_dvd_binary

end A286885
