import FirstCost

/-! Local obstructions over a field at a zero of a phase polynomial. -/
namespace PhaseWord263

theorem squares {F : Type*} [Field F] {w x y z r s t a b c : F}
    (prev : a*w = r+x) (middle : b*x = s+y) (last : c*y = t+z)
    (step : a*r = s) (next : b*s = t) (root : y = 0) :
    s^2 = -x*z ∧ (2*r+x)^2 = x^2+4*w*s := by
  subst y
  have h : t = -z := by linear_combination -last
  constructor
  · linear_combination -s*middle + x*next + x*h
  · linear_combination -4*r*prev + 4*w*step

theorem commonNorm {a b d u v s t : ℚ}
    (h : s^2+d*t^2 = -(a*u+d*b*v))
    (l : 2*s*t = -(a*v+b*u)) :
    (s^2-d*t^2)^2 = (a^2-d*b^2)*(u^2-d*v^2) := by
  linear_combination (s^2+d*t^2-(a*u+d*b*v))*h - d*(2*s*t-(a*v+b*u))*l

open CoverWord263
def phases (p : ℕ) (a b c e : ℤ) (t i : ℕ) : ZMod p :=
  let x := (t:ZMod p)+i-3
  a*x^2+b*x+(if i%2=1 then c else e)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem lastSix :
    rejects (phases 29 4 (-2) (-1) (-1) 3) 3 ∧
    rejects (phases 29 4 2 (-1) (-1) 17) 3 ∧
    rejects (phases 59 5 0 (-1) (-4) 22) 3 ∧
    rejects (phases 71 5 0 (-1) (-2) 46) 3 ∧
    rejects (phases 11 5 0 (-4) (-1) 5) 3 ∧
    rejects (phases 13 5 0 (-2) (-1) 4) 3 := by
  decide +kernel

#print axioms squares
#print axioms commonNorm
#print axioms lastSix
end PhaseWord263
