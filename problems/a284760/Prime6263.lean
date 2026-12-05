import Cube6263
import SquareScreen
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

private theorem seedOrder6263 : orderOf (5 : ZMod 6263) = 6262 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [← npowBinRec_eq_pow]
    decide +kernel
  · intro p hp hpd
    have h : p = 2 ∨ p = 31 ∨ p = 101 := by
      change p ∣ 2 * 31 * 101 at hpd
      rw [hp.dvd_mul, hp.dvd_mul] at hpd
      rcases hpd with (h | h) | h
      · exact Or.inl (Nat.prime_dvd_prime_iff_eq hp (by decide) |>.mp h)
      · exact Or.inr (Or.inl (Nat.prime_dvd_prime_iff_eq hp (by decide) |>.mp h))
      · exact Or.inr (Or.inr (Nat.prime_dvd_prime_iff_eq hp (by decide) |>.mp h))
    rcases h with rfl | rfl | rfl <;> rw [← npowBinRec_eq_pow] <;> decide +kernel

set_option maxRecDepth 8192 in
/-- The two-row square certificate forces class 3289 after the cube test. -/
theorem quartic_zero_6263_class_of_rows (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hp : 6263 ∣ n) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2))
    (hrows : primeSquareRows 6263 3131 5 (by decide) = [1643, 2113]) :
    n ≡ 3289 [MOD 6262] := by
  let : Fact (Nat.Prime 6263) := ⟨by norm_num⟩
  obtain ⟨t, hodd, hc, hcube⟩ :=
    admissible_prime_cube_class_of_quartic_zero n 6263 hn ho (by decide) hp hd
  let k := 6263 * t.val - 3
  have hpos : k ≠ 0 := by
    have := hodd.pos
    omega
  have hmod (a : ℕ) (hh : (6263 : ℤ) ^ a ∣ rangeMoment ℤ 6263 k) :
      rangeMoment (ZMod (6263 ^ a)) 6263 k = 0 := by
    change ((6263 : ℕ) : ℤ) ^ a ∣ rangeMoment ℤ 6263 k at hh
    rw [← Nat.cast_pow] at hh
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
    change Int.castRingHom (ZMod (6263 ^ a)) _ = 0 at hz
    simpa only [rangeMoment, map_sum, map_pow, map_natCast] using hz
  obtain ⟨j, hj, hjmod⟩ := admissible_class_has_chirp_exponent 6263 3131 t.val
    (by decide) (by decide) t.isLt hodd
  have hsq := hmod 2 ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans hcube)
  rw [← powerSum_eq_rangeMoment (by decide) hpos] at hsq
  change (∑ i ∈ Ico (1 : ℕ) 6263, (i : ZMod (6263 ^ 2)) ^ k) = 0 at hsq
  rw [prime_square_moment_eq_of_modEq _ _ _ hjmod] at hsq
  have hm := (mem_primeSquareRows_iff 6263 3131 j 5 hj (by decide) seedOrder6263
    (by decide)).mpr hsq
  rw [hrows, List.mem_cons, List.mem_singleton] at hm
  have hlt : k < 6263 * (6263 - 1) := by
    have := t.isLt
    omega
  rcases hm with rfl | rfl
  · have he : t.val = 3289 := by
      change k % 39218906 = 20599004 at hjmod
      rw [Nat.mod_eq_of_lt hlt] at hjmod
      omega
    simpa only [he] using hc
  · have he : k = 26486224 := by
      change k % 39218906 = 26486224 at hjmod
      rwa [Nat.mod_eq_of_lt hlt] at hjmod
    have hz := hmod 3 hcube
    rw [he] at hz
    exact (cube_moment_6263_4229 hz).elim

end OMA.A284760
