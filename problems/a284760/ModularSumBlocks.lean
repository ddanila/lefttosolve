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

/-- A nonzero canonical modular-sum residue certifies that the prime
power does not divide the associated integer moment. -/
theorem pow_not_dvd_rangeMoment_of_modular_sum (p a k x : ℕ)
    (hs : (∑ i ∈ range p, modularPower (p ^ a) i k) % p ^ a = x)
    (hx : 0 < x) (hlt : x < p ^ a) : ¬ (p : ℤ) ^ a ∣ rangeMoment ℤ p k := by
  intro hd
  have hm : rangeMoment (ZMod (p ^ a)) p k = (x : ZMod (p ^ a)) := by
    have hscaled : rangeMoment (ZMod (p ^ (0 + a))) p k = (x : ZMod (p ^ (0 + a))) := by
      simpa only [pow_zero, one_mul] using scaled_moment_eq_of_modular_sum p 0 a k x hs
    exact (congrArg (fun e => rangeMoment (ZMod (p ^ e)) p k = (x : ZMod (p ^ e)))
      (Nat.zero_add a)).mp hscaled
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (rangeMoment ℤ p k) (p ^ a)).mpr
    (by simpa only [Nat.cast_pow] using hd)
  change Int.castRingHom (ZMod (p ^ a)) _ = 0 at hz
  simp only [rangeMoment, map_sum, map_pow, map_natCast] at hz
  change rangeMoment (ZMod (p ^ a)) p k = 0 at hz
  have hdiv := (ZMod.natCast_eq_zero_iff x (p ^ a)).mp (hm.symm.trans hz)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hx hdiv)

theorem cube_not_dvd_rangeMoment_of_modular_sum (p k x : ℕ)
    (hs : (∑ i ∈ range p, modularPower (p ^ 3) i k) % p ^ 3 = x)
    (hx : 0 < x) (hlt : x < p ^ 3) : ¬ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p k :=
  pow_not_dvd_rangeMoment_of_modular_sum p 3 k x hs hx hlt

end OMA.A284760
