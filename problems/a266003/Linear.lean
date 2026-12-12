import Mathlib

/-! No nonconstant affine output of x⁴ − y³ + z² with x linear, y quadratic and z cubic. -/

namespace A266003

private theorem descent (w h d : ℤ) (hd : d ≠ 0)
    (e : 3*w^2 = d^2 + 6*h^2) : False := by
  induction n : d.natAbs using Nat.strong_induction_on generalizing w h d with
  | h n ih =>
    have eq : (3*w^2 : ZMod 3) = (d : ZMod 3)^2 + 6*(h : ZMod 3)^2 := by
      exact_mod_cast congrArg (fun x : ℤ => (x : ZMod 3)) e
    have dd : 3 ∣ d := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd d 3).mp
      exact (show ∀ x y z : ZMod 3, 3*x^2 = z^2 + 6*y^2 → z = 0 by decide) _ _ _ eq
    obtain ⟨t, rfl⟩ := dd
    have e' : w^2 = 3*t^2 + 2*h^2 := by linarith
    have eq' : (w : ZMod 3)^2 = 3*(t : ZMod 3)^2 + 2*(h : ZMod 3)^2 := by
      exact_mod_cast congrArg (fun x : ℤ => (x : ZMod 3)) e'
    have both := (show ∀ x y z : ZMod 3, x^2 = 3*z^2 + 2*y^2 →
        x = 0 ∧ y = 0 by decide) _ _ _ eq'
    obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 3).mp both.1
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd h 3).mp both.2
    subst w h
    have pos := Int.natAbs_pos.mpr (right_ne_zero_of_mul hd)
    apply ih t.natAbs _ u v t (right_ne_zero_of_mul hd) _ rfl
    · rw [Int.natAbs_mul] at n
      norm_num at n
      omega
    · norm_num at e
      linarith only [e]

private theorem obstruction (w h : ℚ) (e : 3*w^2 = 1 + 6*h^2) : False := by
  apply descent (w.num * h.den) (h.num * w.den) ((w.den : ℤ) * h.den) (by positivity)
  have hw := w.den_pos
  have hh := h.den_pos
  rw [← w.num_div_den, ← h.num_div_den] at e
  field_simp at e
  apply Int.cast_injective (α := ℚ)
  push_cast
  linarith

set_option maxHeartbeats 800000 in
private theorem monic (k h a d b c u v : ℚ) (hu : u ≠ 0)
    (e : ∀ t : ℚ, (k*t+h)^4 - (t^2+a)^3 + (t^3+d*t^2+b*t+c)^2 = u*t+v) : False := by
  have hd : d = 0 := by
    linear_combination (e 3 - 5 * e 2 + 10 * e 1 - 10 * e 0 + 5 * e (-1) - e (-2)) / 240
  subst d
  have hb : k^4 - 3*a + 2*b = 0 := by
    linear_combination (e 2 - 4 * e 1 + 6 * e 0 - 4 * e (-1) + e (-2)) / 24
  have hc : 6*k^2*h^2 - 3*a^2 + b^2 = 0 := by
    linear_combination (e 1 + e (-1) - 2 * e 0) / 2 - hb
  have hk : k ≠ 0 := by
    intro hz
    subst k
    have ha : a = 0 := by
      have hh : a^2 = 0 := by
        linear_combination (2*b+3*a)/3 * hb - 4/3 * hc
      simpa using hh
    subst a
    have hb' : b = 0 := by linarith
    subst b
    apply hu
    linear_combination (e 2 - 8 * e 1 + 7 * e 0) / 6
  apply obstruction ((a+k^4)/(2*k^4)) (h/k^3)
  field_simp
  linear_combination (2*b + 3*a - k^4) * hb - 4 * hc

set_option maxHeartbeats 1500000 in
/-- Even arbitrary rational coefficients cannot give a nonconstant affine output.
The leading coefficients of the quadratic and cubic need not be normalized. -/
theorem noAffine (k h A B C D E F G u v : ℚ) (hu : u ≠ 0)
    (e : ∀ t : ℚ, (k*t+h)^4 - (A*t^2+B*t+C)^3 +
        (D*t^3+E*t^2+F*t+G)^2 = u*t+v) : False := by
  have top : D^2 - A^3 = 0 := by
    linear_combination (e 3 - 6 * e 2 + 15 * e 1 - 20 * e 0 +
      15 * e (-1) - 6 * e (-2) + e (-3)) / 720
  have hA : A ≠ 0 := by
    intro hz
    subst A
    have hz : D = 0 := by simpa using top
    subst D
    have h4 : k^4 + E^2 = 0 := by
      linear_combination (e 2 - 4 * e 1 + 6 * e 0 - 4 * e (-1) + e (-2)) / 24
    have hk : k = 0 := by
      by_contra hn
      have hp : 0 < k^4 := by positivity
      nlinarith
    subst k
    have he : E = 0 := by simpa using h4
    subst E
    have hb : B^3 = 0 := by
      linear_combination (e (-1) - 3 * e 0 + 3 * e 1 - e 2) / 6
    have hz : B = 0 := by simpa using hb
    subst B
    have hf : F^2 = 0 := by
      linear_combination (e (-1) - 2 * e 0 + e 1) / 2
    have hz : F = 0 := by simpa using hf
    subst F
    apply hu
    linear_combination e 0 - e 1
  have hD : D ≠ 0 := by
    intro hz
    simp [hz, hA] at top
  let s := A/D
  let r := -B/(2*A)
  have hs : s ≠ 0 := div_ne_zero hA hD
  have h₂ : A*s^2 = 1 := by
    dsimp [s]
    field_simp
    linarith
  have h₃ : D*s^3 = 1 := by
    dsimp [s]
    field_simp
    linarith
  have hr : 2*A*r+B = 0 := by
    dsimp [r]
    field_simp
    ring
  apply monic (k*s) (k*r+h) (A*r^2+B*r+C) ((3*D*r+E)*s^2)
    ((3*D*r^2+2*E*r+F)*s) (D*r^3+E*r^2+F*r+G) (u*s) (u*r+v) (mul_ne_zero hu hs)
  intro t
  have y : A*(s*t+r)^2+B*(s*t+r)+C = t^2+(A*r^2+B*r+C) := by
    linear_combination t^2 * h₂ + s*t * hr
  have z : D*(s*t+r)^3+E*(s*t+r)^2+F*(s*t+r)+G =
      t^3+((3*D*r+E)*s^2)*t^2+((3*D*r^2+2*E*r+F)*s)*t+(D*r^3+E*r^2+F*r+G) := by
    linear_combination t^3 * h₃
  have et := e (s*t+r)
  rw [y, z, show k*(s*t+r)+h = k*s*t+(k*r+h) by ring] at et
  rw [et]
  ring

/-- Degree two is attainable. The output has either sign, depending on r. -/
theorem quadratic (k t : ℕ) (r : ℤ) (hy : (k : ℤ)^4 ≤ (t : ℤ)^2 + 2*r) :
    ∃ x y z : ℕ, (x : ℤ)^4 - (y : ℤ)^3 + (z : ℤ)^2 =
      ((k : ℤ)^8 - 3*r^2) * (t : ℤ)^2 - (2*r - (k : ℤ)^4)^3 := by
  let w : ℤ := (t : ℤ)^3 + (3*r - 2*(k : ℤ)^4)*t
  refine ⟨k*t, ((t : ℤ)^2 + 2*r - (k : ℤ)^4).toNat, w.natAbs, ?_⟩
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hy), Int.natCast_natAbs, sq_abs, Nat.cast_mul]
  dsimp [w]
  ring

#print axioms noAffine
#print axioms quadratic

end A266003
