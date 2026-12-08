import Mathlib

namespace Heptagonal

def offset (k : ℤ) : ℤ := k * (5 * k - 3) / 2

theorem twice_offset (k : ℤ) : 2 * offset k = k * (5 * k - 3) := by
  have he : k * (5 * k - 3) % 2 = 0 := by
    rw [Int.mul_emod, Int.sub_emod, Int.mul_emod 5]
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk with h | h <;> simp [h]
  unfold offset
  omega

theorem twice_difference (k l : ℤ) :
    2 * (offset k - offset l) = (k - l) * (5 * (k + l) - 3) := by
  rw [mul_sub, twice_offset, twice_offset]
  ring

theorem gap_iff_factors (d : ℤ) :
    (∃ k l : ℤ, offset k - offset l = d) ↔
      ∃ a s : ℤ, (s + a) % 2 = 0 ∧ a * (5 * s - 3) = 2 * d := by
  constructor
  · rintro ⟨k, l, h⟩
    refine ⟨k - l, k + l, by omega, ?_⟩
    rw [← twice_difference, h]
  · rintro ⟨a, s, hParity, hProduct⟩
    have hParity' : (s - a) % 2 = 0 := by omega
    let k := (s + a) / 2
    let l := (s - a) / 2
    have hSum : k + l = s := by dsimp [k, l]; omega
    have hDiff : k - l = a := by dsimp [k, l]; omega
    refine ⟨k, l, ?_⟩
    have h := twice_difference k l
    rw [hSum, hDiff, hProduct] at h
    omega

theorem gap_iff_signed_divisor_pair (d : ℤ) :
    (∃ k l : ℤ, offset k - offset l = d) ↔
      ∃ a b : ℤ, a * b = 2 * d ∧ b % 5 = 2 ∧ a % 2 ≠ b % 2 := by
  rw [gap_iff_factors]
  constructor
  · rintro ⟨a, s, hParity, hProduct⟩
    exact ⟨a, 5 * s - 3, hProduct, by omega, by omega⟩
  · rintro ⟨a, b, hProduct, hResidue, hParity⟩
    let s := (b + 3) / 5
    have h : 5 * s - 3 = b := by dsimp [s]; omega
    exact ⟨a, s, by omega, by rwa [h]⟩

theorem gap_of_odd_factor (d p : ℤ) (hd : p ∣ d) (hp : p % 2 = 1)
    (hResidue : p % 5 = 2 ∨ p % 5 = 3) :
    ∃ k l : ℤ, offset k - offset l = d := by
  rw [gap_iff_signed_divisor_pair]
  obtain ⟨q, rfl⟩ := hd
  rcases hResidue with h | h
  · exact ⟨2 * q, p, by ring, h, by omega⟩
  · exact ⟨-2 * q, -p, by ring, by omega, by omega⟩

theorem gap_of_even_two_exponent (r : ℕ) (q : ℤ) (hq : q % 2 = 1) :
    ∃ k l : ℤ, offset k - offset l = 2 ^ (2 * r) * q := by
  rw [gap_iff_signed_divisor_pair]
  let b : ℤ := 2 ^ (2 * r + 1)
  have hEven : b % 2 = 0 := by
    dsimp [b]
    rw [pow_succ]
    omega
  have hProduct : q * b = 2 * (2 ^ (2 * r) * q) := by
    dsimp [b]
    rw [pow_succ]
    ring
  have hMod : b ≡ (2 : ℤ) * (-1 : ℤ) ^ r [ZMOD 5] := by
    dsimp [b]
    rw [pow_succ, pow_mul, mul_comm (((2 : ℤ) ^ 2) ^ r) 2]
    exact Int.ModEq.mul (Int.ModEq.refl 2)
      (Int.ModEq.pow r (by decide : (2 : ℤ) ^ 2 ≡ -1 [ZMOD 5]))
  change b % 5 = (2 * (-1 : ℤ) ^ r) % 5 at hMod
  rcases neg_one_pow_eq_or ℤ r with hr | hr
  · rw [hr] at hMod
    exact ⟨q, b, hProduct, by omega, by omega⟩
  · rw [hr] at hMod
    exact ⟨-q, -b, by simpa using hProduct, by omega, by omega⟩

theorem no_gap_odd_two_power_mul_five_pow (r j : ℕ) :
    ¬ ∃ k l : ℤ, offset k - offset l = 2 ^ (2 * r + 1) * 5 ^ j := by
  rw [gap_iff_signed_divisor_pair]
  rintro ⟨a, b, hProduct, hResidue, hParity⟩
  let m := 2 * r + 2
  have hNat : a.natAbs * b.natAbs = 2 ^ m * 5 ^ j := by
    have h : a * b = (2 : ℤ) ^ m * 5 ^ j := by
      rw [hProduct]
      dsimp [m]
      rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, pow_succ]
      ring
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  have hb₅ : ¬ 5 ∣ b.natAbs := by
    intro hd
    have hz : (5 : ℤ) ∣ b := Int.natAbs_dvd_natAbs.mp hd
    obtain ⟨u, hu⟩ := hz
    omega
  have hcop := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hb₅).symm
  have hdiv : b.natAbs ∣ 2 ^ m * 5 ^ j := ⟨a.natAbs, by simpa [Nat.mul_comm] using hNat.symm⟩
  obtain ⟨k, hk, hAbs⟩ :=
    (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp ((hcop.pow_right j).dvd_of_dvd_mul_right hdiv)
  have ha : a.natAbs = 2 ^ (m - k) * 5 ^ j := by
    rw [hAbs, show m = (m - k) + k by omega, pow_add] at hNat
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ k)
    simpa [Nat.add_sub_cancel_right, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hNat
  have hkCases : k = 0 ∨ k = m := by
    by_contra hn
    push Not at hn
    have hbEven : b.natAbs % 2 = 0 := by
      rw [hAbs, show k = (k - 1) + 1 by omega, pow_succ]
      omega
    have haEven : a.natAbs % 2 = 0 := by
      rw [ha, show m - k = (m - k - 1) + 1 by omega, pow_succ]
      rw [Nat.mul_assoc, Nat.mul_mod]
      simp
    omega
  have hSign : b = (2 : ℤ) ^ k ∨ b = -(2 : ℤ) ^ k := by
    exact_mod_cast Int.natAbs_eq_iff.mp hAbs
  rcases hkCases with rfl | rfl
  · rcases hSign with rfl | rfl <;> norm_num at hResidue
  · have hPow : (2 : ℤ) ^ m ≡ (-1 : ℤ) ^ (r + 1) [ZMOD 5] := by
      have hk' : m = 2 * (r + 1) := by dsimp [m]; omega
      rw [hk', pow_mul]
      exact Int.ModEq.pow (r + 1) (by decide : (2 : ℤ) ^ 2 ≡ -1 [ZMOD 5])
    have hPow' : (-1 : ℤ) ^ (r + 1) = 1 ∨ (-1 : ℤ) ^ (r + 1) = -1 := by
      exact neg_one_pow_eq_or ℤ (r + 1)
    change (2 : ℤ) ^ m % 5 = (-1 : ℤ) ^ (r + 1) % 5 at hPow
    rcases hSign with he | he <;> rw [he] at hResidue <;>
      rcases hPow' with hh | hh <;> rw [hh] at hPow <;> omega

theorem no_gap_two_mul_five_pow (j : ℕ) :
    ¬ ∃ k l : ℤ, offset k - offset l = 2 * 5 ^ j := by
  simpa using no_gap_odd_two_power_mul_five_pow 0 j

end Heptagonal
