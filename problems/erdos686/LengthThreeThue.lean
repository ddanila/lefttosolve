import Mathlib

namespace Erdos686LengthThree

/-- After removing the common factor from a cubic solution, the positive
cubic difference is a divisor of a constant depending only on the ratio. -/
theorem reduced_cubic_dvd {N u v g : ℤ} (hc : IsCoprime u v)
    (hscale : N*u-v = g^2*(N*u^3-v^3)) :
    N*u^3-v^3 ∣ N^3-N := by
  let d := N*u^3-v^3
  change N*u-v = g^2*d at hscale
  have hd : IsCoprime d u := by
    obtain ⟨r,s,hrs⟩ := hc
    refine ⟨-s*g^2, r+s*N, ?_⟩
    linear_combination hrs + s*hscale
  apply (hd.pow_right (n := 3)).dvd_of_dvd_mul_right
  refine ⟨g^2*((N*u)^2+(N*u)*v+v^2)-1, ?_⟩
  have hg : N*u-v-g^2*d = 0 := sub_eq_zero.mpr hscale
  dsimp [d] at hg ⊢
  linear_combination ((N*u)^2+(N*u)*v+v^2)*hg

#print axioms reduced_cubic_dvd

end Erdos686LengthThree
