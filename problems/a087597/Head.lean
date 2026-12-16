import Mathlib

namespace A087597

private theorem mismatch {x y a b p : ℕ}
    (ten : (10 : ℕ).factorization p = 1) (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (ha : 0 < a) (hb : 0 < b) (eq : 10*x*a^2 = y*b^2) : False := by
  have x0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  have y0 : y ≠ 0 := by rintro rfl; exact hy (dvd_zero _)
  have e := congrArg (fun n : ℕ => n.factorization p) eq
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by decide) x0, Nat.factorization_mul y0 (by positivity)] at e
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    ten, Nat.factorization_eq_zero_of_not_dvd hx, Nat.factorization_eq_zero_of_not_dvd hy] at e
  omega

theorem constant_head {z h w a b : ℕ} (_digit : h < 10)
    (diff : w%10 = (z%10-h)+(h-z%10)) (ne : z%10 ≠ h)
    (ha : 0 < a) (hb : 0 < b) (eq : 10*(9*z+h)*a^2 = w*b^2) : False := by
  by_cases even : 2 ∣ w
  · exact mismatch (p := 5) (by
      rw [show (10 : ℕ) = 2*5 by decide, Nat.factorization_mul (by decide) (by decide),
          Nat.prime_two.factorization, Nat.prime_five.factorization]
      norm_num [Finsupp.single_apply]) (by omega) (by omega) ha hb eq
  · exact mismatch (p := 2) (by
      rw [show (10 : ℕ) = 2*5 by decide, Nat.factorization_mul (by decide) (by decide),
          Nat.prime_two.factorization, Nat.prime_five.factorization]
      norm_num [Finsupp.single_apply]) (by omega) even ha hb eq

#print axioms constant_head
end A087597
