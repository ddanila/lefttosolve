import OMAReductions.R_oeis_a300362_R1
import Mathlib

/-! A reflected pair outside both earlier binary families. -/
namespace A300362SecondReflection
open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

def index (s k : ℕ) := 1353*s^2 + 2710*s*k + 1362*k^2

theorem pair (s k : ℕ) (h : 0 < k) : 1 < a (index s k) := by
  let x := 150*s^2 + 212*s*k + 60*k^2
  let y := 573*s^2 + 1190*s*k + 618*k^2
  let z := 408*s^2 + 856*s*k + 444*k^2
  let w := 573*s^2 + 1136*s*k + 564*k^2
  let Z := 672*s^2 + 1304*s*k + 636*k^2
  let W := 507*s^2 + 1024*s*k + 516*k^2
  have ne : z ≠ Z := by
    have e : Z = z + 264*s^2 + 448*s*k + 192*k^2 := by unfold z Z; ring
    have : 0 < k^2 := by positivity
    omega
  have first : x + 2*y = 36*(s+k)*(36*(s+k)) := by unfold x y; ring
  apply (Set.one_lt_ncard (finite_reps _)).mpr
  refine ⟨(x,y,z,2*w),?_,(x,y,Z,2*W),?_,by simp [ne]⟩
  · have e : z + 2*(2*w) = 3*((30*(s+k))*(30*(s+k))) := by unfold z w; ring
    refine ⟨?_,⟨36*(s+k),first⟩,⟨_,e⟩,⟨30*(s+k),?_⟩,⟨w,two_mul w⟩⟩
    · change x^2 + y^2 + z^2 + (2*w)^2 = _
      unfold x y z w index
      ring
    · change (z + 2*(2*w))/3 = _
      rw [e, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  · have e : Z + 2*(2*W) = 3*((30*(s+k))*(30*(s+k))) := by unfold Z W; ring
    refine ⟨?_,⟨36*(s+k),first⟩,⟨_,e⟩,⟨30*(s+k),?_⟩,⟨W,two_mul W⟩⟩
    · change x^2 + y^2 + Z^2 + (2*W)^2 = _
      unfold x y Z W index
      ring
    · change (Z + 2*(2*W))/3 = _
      rw [e, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

theorem escape (t : ℕ) :
    let n := index (25+170*t) 1
    1 < a n ∧ ¬ 5 ∣ n ∧ n % 17 = 1 ∧
      ∀ u v : ℕ, n ≠ 1219*u^2 + 2432*u*v + 1218*v^2 := by
  intro n
  have e : n = 914737 + 11961200*t + 39101700*t^2 := by unfold n index; ring
  refine ⟨pair _ _ (by decide), ?_, ?_, ?_⟩
  · omega
  · omega
  intro u v eq
  have mod17 : (n : ZMod 17) = 1 := by
    have residue : n % 17 = 1 := by omega
    rw [← ZMod.natCast_mod n 17, residue, Nat.cast_one]
  have sq : (2*1219*(u : ZMod 17) + 2432*v)^2 = 4*1219 := by
    have cast := congrArg (Nat.cast : ℕ → ZMod 17) eq
    push_cast at cast
    rw [mod17] at cast
    have zero : (24344 : ZMod 17) = 0 := by decide
    linear_combination -4*1219*cast - (v : ZMod 17)^2*zero
  exact (by decide : ∀ x : ZMod 17, x^2 ≠ 4*1219) _ sq

#print axioms escape
end A300362SecondReflection
