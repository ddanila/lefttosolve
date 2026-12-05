import QuarticPairing
namespace OMA.A284760

open Finset

set_option maxRecDepth 32768 in
private theorem cube_sum₁ :
    (∑ i ∈ range 6263, modularPower (6263 ^ 3) i 20599004) % (6263 ^ 3) = 0 := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cube_sum₂ :
    (∑ i ∈ range 6263, modularPower (6263 ^ 3) i 26486224) % (6263 ^ 3) = 48207732701 := by
  decide +kernel

/-- The square-test row for class 3289 also passes modulo 6263³. -/
theorem cube_moment_6263_3289 :
    rangeMoment (ZMod (6263 ^ 3)) 6263 20599004 = 0 := by
  simpa using scaled_moment_eq_of_modular_sum 6263 0 3 20599004 0 cube_sum₁

/-- The other square-test row fails modulo 6263³. -/
theorem cube_moment_6263_4229 :
    rangeMoment (ZMod (6263 ^ 3)) 6263 26486224 ≠ 0 := by
  have h := scaled_moment_eq_of_modular_sum 6263 0 3 26486224 _ cube_sum₂
  change (6263 : ZMod (6263 ^ 3)) ^ 0 * _ = _ at h
  simp only [pow_zero, one_mul] at h
  rw [h]
  decide +kernel

end OMA.A284760
