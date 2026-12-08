import Mathlib

namespace MO239499

/-- A prime other than 2 or 3 dividing n² + 3 admits a nontrivial cube root of unity. -/
theorem three_dvd_sub_one_of_dvd_square_add_three {n q : ℕ} (hq : q.Prime)
    (h2 : q ≠ 2) (h3 : q ≠ 3) (hdvd : q ∣ n ^ 2 + 3) : 3 ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn : (n : ZMod q) ^ 2 + 3 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (n ^ 2 + 3) q).mpr hdvd
  have two_ne : (2 : ZMod q) ≠ 0 := by
    intro hz
    exact h2 (((Nat.dvd_prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp hz)).resolve_left hq.ne_one)
  have three_ne : (3 : ZMod q) ≠ 0 := by
    intro hz
    exact h3 (((Nat.dvd_prime Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 q).mp hz)).resolve_left hq.ne_one)
  let x : ZMod q := ((n : ZMod q) - 1) / 2
  have hpoly : x ^ 2 + x + 1 = 0 := by
    dsimp [x]
    field_simp
    linear_combination hn
  have hx : x ≠ 1 := by
    intro he
    rw [he] at hpoly
    exact three_ne (by linear_combination hpoly)
  have hc : x ^ 3 = 1 := by
    linear_combination (x - 1) * hpoly
  have hx0 : x ≠ 0 := by
    intro he
    simp [he] at hc
  have hd : orderOf x = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hc) with h | h
    · exact (hx (orderOf_eq_one_iff.mp h)).elim
    · exact h
  rw [← hd]
  exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hx0)

/-- At most one factor of 3 can occur in an order dividing n² + 3. -/
theorem nine_not_dvd_square_add_three (n : ℕ) : ¬ 9 ∣ n ^ 2 + 3 := by
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  have hr := Nat.mod_lt n (by decide : 0 < 9)
  rw [Nat.add_mod, Nat.pow_mod] at hz
  interval_cases n % 9 <;> simp at hz

/-- The order filter applies to every divisor of a passing value. -/
theorem order_filter {n p : ℕ} (hn : Odd n) (hp : p ∣ n ^ 2 + 4)
    (htest : n ^ 2 + 4 ∣ 2 ^ ((n ^ 2 + 3) / 2) + 1) :
    let d := orderOf (2 : ZMod p)
    (¬ 9 ∣ d) ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ d → 3 ∣ q - 1 := by
  have ht : (2 : ZMod p) ^ ((n ^ 2 + 3) / 2) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr (hp.trans htest)
  have he : 2 * ((n ^ 2 + 3) / 2) = n ^ 2 + 3 := by
    obtain ⟨k, hk⟩ := hn.pow (n := 2)
    omega
  have hsign : (2 : ZMod p) ^ ((n ^ 2 + 3) / 2) = -1 := by
    linear_combination ht
  have hpow : (2 : ZMod p) ^ (n ^ 2 + 3) = 1 := by
    rw [show n ^ 2 + 3 = ((n ^ 2 + 3) / 2) * 2 by omega, pow_mul, hsign]
    ring
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hpow
  exact ⟨fun h => nine_not_dvd_square_add_three n (h.trans hd),
    fun _ hq h2 h3 h => three_dvd_sub_one_of_dvd_square_add_three hq h2 h3 (h.trans hd)⟩

end MO239499
