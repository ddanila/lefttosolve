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

theorem no_gap_two_mul_five_pow (j : ℕ) :
    ¬ ∃ k l : ℤ, offset k - offset l = 2 * 5 ^ j := by
  rw [gap_iff_signed_divisor_pair]
  rintro ⟨a, b, hProduct, hResidue, hParity⟩
  have hb₅ : ¬ 5 ∣ b.natAbs := by
    intro hd
    have hz : (5 : ℤ) ∣ b := Int.natAbs_dvd_natAbs.mp hd
    obtain ⟨u, hu⟩ := hz
    omega
  have hcop := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hb₅).symm
  have hdiv : b.natAbs ∣ 4 * 5 ^ j := by
    have hz : b ∣ (4 : ℤ) * 5 ^ j := ⟨a, by linarith⟩
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hz
  have hfour := (hcop.pow_right j).dvd_of_dvd_mul_right hdiv
  have hn := Nat.le_of_dvd (by decide : 0 < 4) hfour
  have hLower : -4 ≤ b := by omega
  have hUpper : b ≤ 4 := by omega
  obtain rfl | rfl : b = 2 ∨ b = -3 := by omega
  · norm_num at hParity hProduct
    omega
  · norm_num at hfour

end Heptagonal
