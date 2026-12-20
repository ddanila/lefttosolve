import Mathlib

/-! Signed increments, including the case of noninvertible inputs. -/
namespace Jump263

theorem jump (b c u p t : ℤ) (e : b^2*u+t = (b+c)*p) :
    t-p ≡ b^2*(p-u) [ZMOD p] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨b^2+1-b-c,?_⟩
  linear_combination -e

theorem jacobi (b c u t : ℤ) (p m : ℕ) (hm : m ∣ p)
    (e : b^2*u+t = (b+c)*p) (unit : b.gcd m = 1) :
    jacobiSym (t-p) m = jacobiSym (p-u) m := by
  have eq := (jump b c u p t e).of_dvd (show (m:ℤ) ∣ p by exact_mod_cast hm)
  rw [jacobiSym.mod_left' eq, jacobiSym.mul_left, jacobiSym.sq_one' unit, one_mul]

theorem loss (b c u p t : ℤ) (e : b^2*u+t = (b+c)*p) (m : ℤ) (div : m ∣ p) :
    m ∣ t-p ↔ m ∣ b^2*(p-u) := by
  have d := Int.modEq_iff_dvd.mp ((jump b c u p t e).of_dvd div)
  constructor
  · intro h
    simpa using dvd_add d h
  · intro h
    simpa using dvd_sub h d

theorem eight (b c u p t : ℤ) (e : b^2*u+t = (b+c)*p)
    (div : 8 ∣ p) (odd : Odd b) : t-p ≡ p-u [ZMOD 8] := by
  obtain ⟨k,h⟩ := odd
  have sq : b^2 ≡ 1 [ZMOD 8] := by
    apply Int.modEq_iff_dvd.mpr
    rcases Int.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact ⟨-j*(2*j+1),by rw [h,hj]; ring⟩
    · exact ⟨-(j+1)*(2*j+1),by rw [h,hj]; ring⟩
  exact ((jump b c u p t e).of_dvd div).trans (by simpa using sq.mul_right (p-u))

/-- The factor on the outgoing numerator must be retained. -/
theorem reduced (b c u p t g f : ℤ) (e : b^2*u+g*f*t = (b+c)*g*p) :
    f*t-p ≡ b^2*(p-u) [ZMOD p] ∨ g ≠ 1 := by
  by_cases h : g = 1
  · left
    exact jump b c u p (f*t) (by simpa [h] using e)
  exact Or.inr h

#print axioms jump
#print axioms jacobi
#print axioms loss
#print axioms eight
#print axioms reduced
end Jump263
