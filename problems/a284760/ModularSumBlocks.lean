import QuarticPairing

namespace OMA.A284760

open Finset

/-- A consecutive block of a modular power sum. -/
def modularSumBlock (modulus exponent start count : ℕ) : ℕ :=
  (∑ i ∈ range count, modularPower modulus (start + i) exponent) % modulus

theorem modularSumBlock_join (modulus exponent start n m low high total : ℕ)
    (hl : modularSumBlock modulus exponent start n = low)
    (hh : modularSumBlock modulus exponent (start + n) m = high)
    (ht : (low + high) % modulus = total) :
    modularSumBlock modulus exponent start (n + m) = total := by
  unfold modularSumBlock at *
  rw [sum_range_add]
  simp only [← Nat.add_assoc]
  rw [Nat.add_mod, hl, hh, ht]

theorem modularSumBlock_at_zero (modulus exponent count : ℕ) :
    modularSumBlock modulus exponent 0 count =
      (∑ i ∈ range count, modularPower modulus i exponent) % modulus := by
  simp only [modularSumBlock, Nat.zero_add]

/-- A nonzero canonical modular-sum residue certifies that the cube
does not divide the associated integer moment. -/
theorem cube_not_dvd_rangeMoment_of_modular_sum (p k x : ℕ)
    (hs : (∑ i ∈ range p, modularPower (p ^ 3) i k) % p ^ 3 = x)
    (hx : 0 < x) (hlt : x < p ^ 3) : ¬ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p k := by
  intro hd
  have hm := scaled_moment_eq_of_modular_sum p 0 3 k x hs
  change (p : ZMod (p ^ 3)) ^ 0 * _ = _ at hm
  simp only [pow_zero, one_mul] at hm
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (rangeMoment ℤ p k) (p ^ 3)).mpr
    (by simpa only [Nat.cast_pow] using hd)
  change Int.castRingHom (ZMod (p ^ 3)) _ = 0 at hz
  simp only [rangeMoment, map_sum, map_pow, map_natCast] at hz
  change rangeMoment (ZMod (p ^ 3)) p k = 0 at hz
  have hdiv := (ZMod.natCast_eq_zero_iff x (p ^ 3)).mp (hm.symm.trans hz)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hx hdiv)

end OMA.A284760
