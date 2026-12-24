import CubicObstruction

/-! Integral coordinates, trace divisors and common-prime tests for cubic tails. -/
namespace Nonmonic263
open CubicObstruction263

section
variable {K : Type} [CommRing K]

def U (a b c : K) := 3*a*c-b^2
def X (a b c : K) := -4*U a b c-12*a^2
def Y (a b c d : K) := 8*b^3-36*a*b*c+108*a^2*d

theorem curve (a b c d : K) :
    Y a b c d ^ 2 = X a b c ^ 3 + 9*a^2*X a b c ^ 2 +
      432*a^2*invariant a b c d := by
  unfold X U Y invariant
  ring

theorem recover (a b c d : ℤ) :
    3*a ∣ U a b c + b^2 ∧ 108*a^2 ∣ Y a b c d - 8*b^3+36*a*b*c := by
  unfold U Y
  exact ⟨⟨c,by ring⟩,⟨d,by ring⟩⟩

theorem traceFactor (t u v : K) :
    (t+u+1)^2*((t-u-1)^2-4*(4*u+1)*(u+1))-108*(2*t+6*u+3)*v^2 =
    (t^2-9*u^2-12*u-3)^2 - 4*((u+1)^2*(4*u+1)+27*v^2)*(2*t+6*u+3) := by
  ring

def N (s u t : K) := 2*t+2*u+3*s
def W (s u t : K) := t^2-u^2-4*s*u-3*s^2

theorem clear (a u t r : K) :
    (W (a^2) (3*a^2*u) (a^2*t))^2 -
      4*(a^4*r)*a^2*N (a^2) (3*a^2*u) (a^2*t) =
      a^8*((t^2-9*u^2-12*u-3)^2 - 4*r*(2*t+6*u+3)) := by
  unfold W N
  ring

theorem divisor (s u t r : K) (h : W s u t ^ 2 = 4*r*s*N s u t) :
    N s u t+s ∣ 16*s^2*(s^2+4*r) := by
  let k := N s u t-7*s-4*u
  refine ⟨64*r*s-(N s u t+s)*k^2-8*s^2*k,?_⟩
  unfold k N W at *
  linear_combination 16*h

theorem reconstruction (s u t : K) :
    4*(N s u t+s)*u = N s u t^2-6*s*N s u t-3*s^2-4*W s u t := by
  unfold N W
  ring

theorem shadow (p a b c d : K) :
    invariant (p*a) (p*b) c d = 4*p*a*c^3 + p^2 *
      (p^2*a^4+6*c*p*a^3+(-2*p^2*b^2+9*c^2+27*d^2)*a^2+
       (-6*c*p*b^2-18*d*c*b)*a+p^2*b^4+4*d*p*b^3-c^2*b^2) := by
  unfold invariant
  ring

theorem constantShadow (p a b c d : K) :
    invariant (p*a) (p*b) (p*c) d = 27*p^2*a^2*d^2 + p^3 *
      (p*a^4+6*c*p*a^3+(-2*p*b^2+9*p*c^2)*a^2+
       (-6*c*p*b^2-18*d*c*b+4*p*c^3)*a+p*b^4+4*d*b^3-p*c^2*b^2) := by
  unfold invariant
  ring

theorem singular (u v : K) :
    4*((u+1)^2*(4*u+1)+27*v^2)+1 = (2*u+1)^2*(4*u+5)+108*v^2 := by
  ring

theorem powerWord (m : ℕ) {x y z b c : ZMod m}
    (prev : b^2*x = (b+c)*y) (root : c^2*y = -z) :
    (c*y)^2 = -y*z ∧ (2*x*b-y)^2 = y^2+4*x*(c*y) :=
  squares prev root
end

theorem bounded (a u t r : ℤ) (ha : a ≠ 0) (good : a^4+4*r ≠ 0)
    (trace : W (a^2) u t ^ 2 = 4*r*a^2*N (a^2) u t) :
    0 < (N (a^2) u t+a^2).natAbs ∧
    (N (a^2) u t+a^2).natAbs ≤ (16*a^4*(a^4+4*r)).natAbs := by
  have d := divisor _ _ _ _ trace
  rw [← pow_mul,show 2*2 = 4 by decide] at d
  have h : 16*a^4*(a^4+4*r) ≠ 0 := mul_ne_zero (mul_ne_zero (by decide)
    (pow_ne_zero _ ha)) good
  exact ⟨Int.natAbs_pos.mpr (ne_zero_of_dvd_ne_zero h d),
    Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr d)⟩

/-- Each row lists the coefficient vectors still possible at one sieve prime.
The generation of these rows, including saturation, is external. -/
def rejects (rank modulus : ℕ) (rows : List (Finset (Fin rank → Fin modulus))) : Bool :=
  decide (∀ v : Fin rank → Fin modulus, ∃ row ∈ rows, v ∉ row)

theorem noVector {rank modulus : ℕ} {rows : List (Finset (Fin rank → Fin modulus))}
    (bad : rejects rank modulus rows = true) (v : Fin rank → Fin modulus)
    (compatible : ∀ row ∈ rows, v ∈ row) : False := by
  unfold rejects at bad
  obtain ⟨row,h,e⟩ := of_decide_eq_true bad v
  exact e (compatible row h)

theorem uniform {r : ℤ} (sign : r % 40 = 1 ∨ r % 40 = 39)
    (eight : r%8 = 3 ∨ r%8 = 5 ∨ r%8 = 7)
    (five : r%5 = 1 ∨ r%5 = 2 ∨ r%5 = 3) : False := by
  omega

theorem singularSize {q : ℝ} (large : 4 ≤ |q|) :
    -20412*q^6+24300*q^4+24624*q^3-15228*q^2+8208*q-8811 < 0 ∧
    -26244*q^6-47628*q^4+23760*q^3+49788*q^2+7920*q+21837 < 0 := by
  have b : 4 ≤ q ∨ 4 ≤ -q := by
    rcases le_abs.mp large with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases b with h|h
  · have l (k : ℕ) := pow_nonneg (show 0 ≤ q-4 by linarith) k
    constructor <;> linarith [l 1,l 2,l 3,l 4,l 5,l 6]
  · have l (k : ℕ) := pow_nonneg (show 0 ≤ -q-4 by linarith) k
    constructor <;> linarith [l 1,l 2,l 3,l 4,l 5,l 6]

#print axioms noVector
#print axioms uniform
#print axioms singularSize
#print axioms curve
#print axioms recover
#print axioms traceFactor
#print axioms clear
#print axioms divisor
#print axioms reconstruction
#print axioms shadow
#print axioms constantShadow
#print axioms singular
#print axioms powerWord
#print axioms bounded
end Nonmonic263
