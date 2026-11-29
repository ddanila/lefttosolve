import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace A387171

def distinctPartsThree (x : ℚ) : ℚ :=
  x^6 / ((1-x)*(1-x^2)*(1-x^3))

def distinctPartsFour (x : ℚ) : ℚ :=
  x^10 / ((1-x)*(1-x^2)*(1-x^3)*(1-x^4))

def weightedPartsThree (x : ℚ) : ℚ :=
  distinctPartsThree x * (5 + x/(1-x) + 2*x^2/(1-x^2) + 3*x^3/(1-x^3))

def firstPowers (y : ℚ) : ℚ := y/(1-y)^2
def secondPowers (y : ℚ) : ℚ := y*(1+y)/(1-y)^3
def thirdPowers (y : ℚ) : ℚ := y*(1+4*y+y^2)/(1-y)^4

def splitFamilies (x : ℚ) : ℚ :=
  let y := x^2
  x^2*(4*thirdPowers y-firstPowers y) +
    x*(4*thirdPowers y-9/2*secondPowers y+1/2*firstPowers y)

theorem family_series_identity (x : ℚ)
    (h1 : 1-x ≠ 0) (h2 : 1-x^2 ≠ 0) (h3 : 1-x^3 ≠ 0) (h4 : 1-x^4 ≠ 0)
    (hp1 : 1+x ≠ 0) (hp2 : 1+x^2 ≠ 0) (hp3 : 1+x+x^2 ≠ 0) :
    distinctPartsFour x + weightedPartsThree x + splitFamilies x =
      x^4 * (3 + 18*x + 47*x^2 + 86*x^3 + 105*x^4 + 107*x^5 +
        77*x^6 + 45*x^7 + 17*x^8 + 5*x^9) /
        ((1-x)^4 * (1+x)^3 * (1+x^2) * (1+x+x^2)^2) := by
  unfold distinctPartsFour weightedPartsThree distinctPartsThree splitFamilies
    firstPowers secondPowers thirdPowers
  dsimp
  field_simp
  ring

#print axioms family_series_identity

end A387171
