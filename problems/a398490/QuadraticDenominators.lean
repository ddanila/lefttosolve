import PrimeBalance

namespace A398490

/-- At a simple odd prime root, divisibility of both conjugate evaluations
forces divisibility of both quadratic coordinates to the same precision. -/
theorem prime_pow_dvd_coordinates {p a b r : ℤ} {n : ℕ}
    (hp : Prime p) (hsimple : ¬ p ∣ 2 * r)
    (hplus : p^n ∣ a + r*b) (hminus : p^n ∣ a - r*b) :
    p^n ∣ a ∧ p^n ∣ b := by
  have htwo : ¬ p ∣ 2 := fun h => hsimple (dvd_mul_of_dvd_left h r)
  constructor
  · apply hp.pow_dvd_of_dvd_mul_left n htwo
    rw [show 2*a = (a+r*b)+(a-r*b) by ring]
    exact dvd_add hplus hminus
  · apply hp.pow_dvd_of_dvd_mul_left n hsimple
    rw [show (2*r)*b = (a+r*b)-(a-r*b) by ring]
    exact dvd_sub hplus hminus

end A398490
