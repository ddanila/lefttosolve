import OMAReductions.R_oeis_a300362_R1
import Mathlib

/-! A second representation at 7(a²+Db²)² for D = 2 or 6 in a sector of the binary norm form. -/
namespace A300362Binary
open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

private theorem pair (p r s x y z w : ℕ)
    (norm : (5*x)^2 + (5*y)^2 + (5*z)^2 + (2*(5*w))^2 = (5*(7*p^2))^2)
    (first : 5*x + 2*(5*y) = 5*(r*r))
    (second : 5*z + 4*(5*w) = 5*(3*(s*s)))
    (diff : p*p ≠ x) : 1 < a (7*p^2) := by
  have h : z + 2*(2*w) = 3*(s*s) := by omega
  have rep : P (7*p^2) x y z (2*w) := by
    refine ⟨?_,⟨r,by omega⟩,⟨s*s,h⟩,⟨s,?_⟩,⟨w,by omega⟩⟩
    · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 25)
      linear_combination norm
    · rw [h,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have seed : P 7 1 4 4 4 :=
    ⟨by decide,⟨3,rfl⟩,by decide,⟨2,rfl⟩,⟨2,rfl⟩⟩
  have base := scale 7 p 1 4 4 4 seed
  rw [show p*p*7 = 7*p^2 by ring, mul_one] at base
  apply (Set.one_lt_ncard (finite_reps _)).mpr
  exact ⟨(p*p,p*p*4,p*p*4,p*p*4),base,(x,y,z,2*w),rep,
    fun eq => diff (congrArg Prod.fst eq)⟩

namespace Two

-- The numerators of x, y, z and w/2 after writing a = 4b+t.
private def X (b t : ℕ) := 1812*b^4 + 2400*b^3*t + 920*b^2*t^2 + 128*b*t^3 + 5*t^4
private def Y (b t : ℕ) := 9984*b^4 + 8700*b^3*t + 2780*b^2*t^2 + 386*b*t^3 + 20*t^4
private def Z (b t : ℕ) := 5040*b^4 + 4392*b^3*t + 1604*b^2*t^2 + 284*b*t^3 + 20*t^4
private def W (b t : ℕ) := 240*b^4 + 1002*b^3*t + 634*b^2*t^2 + 139*b*t^3 + 10*t^4

private theorem integral (b t : ℕ) (h : 5 ∣ (4*b+t)*b) :
    5 ∣ X b t ∧ 5 ∣ Y b t ∧ 5 ∣ Z b t ∧ 5 ∣ W b t := by
  have table : ∀ b t : ZMod 5, (4*b+t)*b = 0 →
      1812*b^4 + 2400*b^3*t + 920*b^2*t^2 + 128*b*t^3 + 5*t^4 = 0 ∧
      9984*b^4 + 8700*b^3*t + 2780*b^2*t^2 + 386*b*t^3 + 20*t^4 = 0 ∧
      5040*b^4 + 4392*b^3*t + 1604*b^2*t^2 + 284*b*t^3 + 20*t^4 = 0 ∧
      240*b^4 + 1002*b^3*t + 634*b^2*t^2 + 139*b*t^3 + 10*t^4 = 0 := by decide
  unfold X Y Z W
  simp only [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  exact table b t h

theorem seven (u b : ℕ) (hb : 0 < b) (hu : 4*b ≤ u) (hd : 5 ∣ u*b) :
    1 < a (7*(u^2+2*b^2)^2) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hu
  let p := (4*b+t)^2+2*b^2
  let r := 66*b^2 + 30*b*t + 3*t^2
  let s := 20*b^2 + 14*b*t + 2*t^2
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩ := integral b t hd
  have norm : X b t ^ 2 + Y b t ^ 2 + Z b t ^ 2 + (2*W b t)^2 = (5*(7*p^2))^2 := by
    unfold X Y Z W p
    ring
  have first : X b t + 2*Y b t = 5*(r*r) := by unfold X Y r; ring
  have second : Z b t + 4*W b t = 5*(3*(s*s)) := by unfold Z W s; ring
  rw [hx,hy,hz,hw] at norm
  rw [hx,hy] at first
  rw [hz,hw] at second
  have gap : X b t = 5*(p*p) + 12*(4*b+t)*b*(4*b^2+19*b*t+4*t^2) := by
    unfold X p
    ring
  have diff : p*p < x := by
    have pos : 0 < 12*(4*b+t)*b*(4*b^2+19*b*t+4*t^2) := by positivity
    omega
  exact pair p r s x y z w norm first second diff.ne

example : 1 < a (7*227^2) := seven 15 1 (by decide) (by decide) (by decide)

end Two

namespace Six

-- The numerators of x, y, z and w/2 after writing a = 4b+t.
private def X (b t : ℕ) := 11956*b^4 + 4704*b^3*t + 980*b^2*t^2 + 112*b*t^3 + 5*t^4
private def Y (b t : ℕ) := 135632*b^4 + 64288*b^3*t + 10920*b^2*t^2 + 784*b*t^3 + 20*t^4
private def Z (b t : ℕ) := 104272*b^4 + 44688*b^3*t + 7616*b^2*t^2 + 616*b*t^3 + 20*t^4
private def W (b t : ℕ) := 392*b^4 + 6468*b^3*t + 2296*b^2*t^2 + 266*b*t^3 + 10*t^4

private theorem integral (b t : ℕ) (h : 5 ∣ (8*b+t)*b) :
    5 ∣ X b t ∧ 5 ∣ Y b t ∧ 5 ∣ Z b t ∧ 5 ∣ W b t := by
  have table : ∀ b t : ZMod 5, (8*b+t)*b = 0 →
      11956*b^4 + 4704*b^3*t + 980*b^2*t^2 + 112*b*t^3 + 5*t^4 = 0 ∧
      135632*b^4 + 64288*b^3*t + 10920*b^2*t^2 + 784*b*t^3 + 20*t^4 = 0 ∧
      104272*b^4 + 44688*b^3*t + 7616*b^2*t^2 + 616*b*t^3 + 20*t^4 = 0 ∧
      392*b^4 + 6468*b^3*t + 2296*b^2*t^2 + 266*b*t^3 + 10*t^4 = 0 := by decide
  unfold X Y Z W
  simp only [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  exact table b t h

theorem seven (u b : ℕ) (hb : 0 < b) (hu : 8*b ≤ u) (hd : 5 ∣ u*b) :
    1 < a (7*(u^2+6*b^2)^2) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hu
  let p := (8*b+t)^2+6*b^2
  let r := 238*b^2 + 56*b*t + 3*t^2
  let s := 84*b^2 + 28*b*t + 2*t^2
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩⟩ := integral b t hd
  have norm : X b t ^ 2 + Y b t ^ 2 + Z b t ^ 2 + (2*W b t)^2 = (5*(7*p^2))^2 := by
    unfold X Y Z W p
    ring
  have first : X b t + 2*Y b t = 5*(r*r) := by unfold X Y r; ring
  have second : Z b t + 4*W b t = 5*(3*(s*s)) := by unfold Z W s; ring
  rw [hx,hy,hz,hw] at norm
  rw [hx,hy] at first
  rw [hz,hw] at second
  have gap : 5*(p*p) = X b t + (12544*b^4 + 6496*b^3*t + 1000*b^2*t^2 + 48*b*t^3) := by
    unfold X p
    ring
  have pos : 0 < 12544*b^4 + 6496*b^3*t + 1000*b^2*t^2 + 48*b*t^3 := by positivity
  exact pair p r s x y z w norm first second (by omega)

example : 1 < a (7*631^2) := seven 25 1 (by decide) (by decide) (by decide)

end Six
end A300362Binary
