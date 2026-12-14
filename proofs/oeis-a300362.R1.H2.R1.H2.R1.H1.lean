import OMAReductions.R_oeis_a300362_R1_H2_R1_H2_R1
import Mathlib

/-! Second representations at 7(u² + 2b²)², without restrictions modulo 5.
The four polynomial entries are 5x, 5y, 5z and 5w/2. -/
namespace A300362Sector
open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

private lemma unpack {X : ℤ} (h : 0 ≤ X) (d : 5 ∣ X) :
    ∃ x : ℕ, X = 5*x := by
  obtain ⟨i,rfl⟩ := d
  exact ⟨i.toNat,by omega⟩

private theorem pair (p : ℕ) (X Y Z W r s : ℤ)
    (norm : X^2 + Y^2 + Z^2 + (2*W)^2 = (5*(7*(p:ℤ)^2))^2)
    (first : X + 2*Y = 5*r^2) (second : Z + 4*W = 5*(3*s^2))
    (diff : X ≠ 5*(p:ℤ)^2 ∨ Y ≠ 20*(p:ℤ)^2 ∨ Z ≠ 20*(p:ℤ)^2 ∨ W ≠ 10*(p:ℤ)^2)
    (pos : 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 ≤ W)
    (dvd : 5 ∣ X ∧ 5 ∣ Y ∧ 5 ∣ Z ∧ 5 ∣ W) : 1 < a (7*p^2) := by
  obtain ⟨x,rfl⟩ := unpack pos.1 dvd.1
  obtain ⟨y,rfl⟩ := unpack pos.2.1 dvd.2.1
  obtain ⟨z,rfl⟩ := unpack pos.2.2.1 dvd.2.2.1
  obtain ⟨w,rfl⟩ := unpack pos.2.2.2 dvd.2.2.2
  have rep : P (7*p^2) x y z (2*w) := by
    have hr : x + 2*y = r.natAbs * r.natAbs := by
      have h : (x:ℤ) + 2*y = r^2 := by omega
      have hr' : (r.natAbs : ℤ)^2 = r^2 := by simp
      rw [← hr'] at h
      rw [← sq]
      exact_mod_cast h
    have hs : z + 2*(2*w) = 3*(s.natAbs*s.natAbs) := by
      have h : (z:ℤ) + 2*(2*w) = 3*s^2 := by omega
      have hs' : (s.natAbs : ℤ)^2 = s^2 := by simp
      rw [← hs'] at h
      rw [← sq]
      exact_mod_cast h
    refine ⟨?_,⟨_,hr⟩,⟨_,hs⟩,⟨s.natAbs,?_⟩,⟨w,by omega⟩⟩
    · norm_cast at norm
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 25)
      linear_combination norm
    · rw [hs,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have seed : P 7 1 4 4 4 :=
    ⟨by decide,⟨3,rfl⟩,by decide,⟨2,rfl⟩,⟨2,rfl⟩⟩
  have base := scale 7 p 1 4 4 4 seed
  rw [show p*p*7 = 7*p^2 by ring, mul_one] at base
  apply (Set.one_lt_ncard (finite_reps _)).mpr
  refine ⟨(p*p,p*p*4,p*p*4,p*p*4),base,(x,y,z,2*w),rep,?_⟩
  intro eq
  simp only [Prod.mk.injEq] at eq
  norm_cast at diff
  simp only [sq] at diff
  omega


-- An even first parameter allows the same formulas to be divided by four.
private def Good (u p : ℕ) : Prop :=
  1 < a (7*p^2) ∧ (Even u → ∀ q : ℕ, p = 2*q → 1 < a (7*q^2))

private theorem both (u : ℕ) (p : ℕ) (X Y Z W r s : ℤ)
    (norm : X^2 + Y^2 + Z^2 + (2*W)^2 = (5*(7*(p:ℤ)^2))^2)
    (first : X + 2*Y = 5*r^2) (second : Z + 4*W = 5*(3*s^2))
    (diff : X ≠ 5*(p:ℤ)^2 ∨ Y ≠ 20*(p:ℤ)^2 ∨ Z ≠ 20*(p:ℤ)^2 ∨ W ≠ 10*(p:ℤ)^2)
    (pos : 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 ≤ W)
    (dvd : 5 ∣ X ∧ 5 ∣ Y ∧ 5 ∣ Z ∧ 5 ∣ W)
    (div : Even u → 4 ∣ X ∧ 4 ∣ Y ∧ 4 ∣ Z ∧ 4 ∣ W ∧ 2 ∣ r ∧ 2 ∣ s) :
    Good u p := by

  refine ⟨pair p X Y Z W r s norm first second diff pos dvd, ?_⟩
  rintro ev q rfl
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩,⟨w,rfl⟩,⟨i,rfl⟩,⟨j,rfl⟩⟩ := div ev
  push_cast at norm diff
  apply pair q x y z w i j
  · apply mul_left_cancel₀ (by decide : (16 : ℤ) ≠ 0)
    linear_combination norm
  · apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    linear_combination first
  · apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    linear_combination second
  · rw [mul_pow] at diff
    omega
  · omega
  · omega

private lemma dvd_five (v : ℤ) : 5 ∣ v ↔ (v : ZMod 5) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).symm

private theorem farA (u b : ℕ) (hb : 0 < b) (hl : 6*b ≤ u)
    (hm : (u : ZMod 5) = (b : ZMod 5) ∨ (u : ZMod 5) = 3*(b : ZMod 5)) :
    Good u (u^2+2*b^2) := by
  let U : ℤ := u
  let B : ℤ := b
  let l := B
  let h := U - 6*B
  have lp : 0 < l := by unfold l B; omega
  have hp : 0 ≤ h := by unfold h U B; omega
  let X := U^4 + 48*U^3*B - 152*U^2*B^2 - 96*U*B^3 + 4*B^4
  let Y := 22*U^4 + 66*U^3*B + 76*U^2*B^2 - 132*U*B^3 + 88*B^4
  let Z := 8*U^4 - 12*U^3*B - 172*U^2*B^2 + 24*U*B^3 + 32*B^4
  let W := 13*U^4 - 27*U^3*B - 2*U^2*B^2 + 54*U*B^3 + 52*B^4
  apply both _ _ X Y Z W (3*U^2 + 6*U*B - 6*B^2) (2*U^2 - 2*U*B - 4*B^2)
  · push_cast
    dsimp [X,Y,Z,W,U,B]
    ring
  · dsimp [X,Y,U,B]
    ring
  · dsimp [Z,W,U,B]
    ring
  · left
    push_cast
    change X ≠ 5*(U^2+2*B^2)^2
    have e : 1*(5*(U^2+2*B^2)^2 - X) = 4*h^4 + 48*h^3*l + 172*h^2*l^2 + 432*h*l^3 + 1600*l^4 := by
      dsimp [X,h,l]
      ring
    have ep : 0 < 4*h^4 + 48*h^3*l + 172*h^2*l^2 + 432*h*l^3 + 1600*l^4 := by positivity
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · have e : 1*X = h^4 + 72*h^3*l + 928*h^2*l^2 + 4128*h*l^3 + 5620*l^4 := by
        dsimp [X,h,l]
        ring
      have ep : 0 ≤ h^4 + 72*h^3*l + 928*h^2*l^2 + 4128*h*l^3 + 5620*l^4 := by positivity
      omega
    · have e : 1*Y = 22*h^4 + 594*h^3*l + 6016*h^2*l^2 + 26916*h*l^3 + 44800*l^4 := by
        dsimp [Y,h,l]
        ring
      have ep : 0 ≤ 22*h^4 + 594*h^3*l + 6016*h^2*l^2 + 26916*h*l^3 + 44800*l^4 := by positivity
      omega
    · have e : 1*Z = 8*h^4 + 180*h^3*l + 1340*h^2*l^2 + 3576*h*l^3 + 1760*l^4 := by
        dsimp [Z,h,l]
        ring
      have ep : 0 ≤ 8*h^4 + 180*h^3*l + 1340*h^2*l^2 + 3576*h*l^3 + 1760*l^4 := by positivity
      omega
    · have e : 1*W = 13*h^4 + 285*h^3*l + 2320*h^2*l^2 + 8346*h*l^3 + 11320*l^4 := by
        dsimp [W,h,l]
        ring
      have ep : 0 ≤ 13*h^4 + 285*h^3*l + 2320*h^2*l^2 + 8346*h*l^3 + 11320*l^4 := by positivity
      omega
  · have check : ∀ u b : ZMod 5, (u = b ∨ u = 3*b) →
        u^4 + 48*u^3*b - 152*u^2*b^2 - 96*u*b^3 + 4*b^4 = 0 ∧
        22*u^4 + 66*u^3*b + 76*u^2*b^2 - 132*u*b^3 + 88*b^4 = 0 ∧
        8*u^4 - 12*u^3*b - 172*u^2*b^2 + 24*u*b^3 + 32*b^4 = 0 ∧
        13*u^4 - 27*u^3*b - 2*u^2*b^2 + 54*u*b^3 + 52*b^4 = 0 := by decide
    dsimp [X,Y,Z,W,U,B]
    simp only [dvd_five]
    push_cast
    exact check u b hm
  · rintro ⟨k,hk⟩
    have hu : U = 2*(k : ℤ) := by unfold U; omega
    dsimp [X,Y,Z,W]
    rw [hu]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact ⟨B^4 - 48*B^3*(k : ℤ) - 152*B^2*(k : ℤ)^2 + 96*B*(k : ℤ)^3 + 4*(k : ℤ)^4, by ring⟩
    · exact ⟨22*B^4 - 66*B^3*(k : ℤ) + 76*B^2*(k : ℤ)^2 + 132*B*(k : ℤ)^3 + 88*(k : ℤ)^4, by ring⟩
    · exact ⟨8*B^4 + 12*B^3*(k : ℤ) - 172*B^2*(k : ℤ)^2 - 24*B*(k : ℤ)^3 + 32*(k : ℤ)^4, by ring⟩
    · exact ⟨13*B^4 + 27*B^3*(k : ℤ) - 2*B^2*(k : ℤ)^2 - 54*B*(k : ℤ)^3 + 52*(k : ℤ)^4, by ring⟩
    · exact ⟨-3*B^2 + 6*B*(k : ℤ) + 6*(k : ℤ)^2, by ring⟩
    · exact ⟨-2*B^2 - 2*B*(k : ℤ) + 4*(k : ℤ)^2, by ring⟩

private theorem farB (u b : ℕ) (hb : 0 < b) (hl : 4*b ≤ u)
    (hm : (u : ZMod 5) = 2*(b : ZMod 5) ∨ (u : ZMod 5) = 4*(b : ZMod 5)) :
    Good u (u^2+2*b^2) := by
  let U : ℤ := u
  let B : ℤ := b
  let l := B
  let h := U - 4*B
  have lp : 0 < l := by unfold l B; omega
  have hp : 0 ≤ h := by unfold h U B; omega
  let X := 13*U^4 + 24*U^3*B + 136*U^2*B^2 - 48*U*B^3 + 52*B^4
  let Y := 16*U^4 + 78*U^3*B - 68*U^2*B^2 - 156*U*B^3 + 64*B^4
  let Z := 20*U^4 - 36*U^3*B + 116*U^2*B^2 + 72*U*B^3 + 80*B^4
  let W := 10*U^4 - 21*U^3*B - 74*U^2*B^2 + 42*U*B^3 + 40*B^4
  apply both _ _ X Y Z W (3*U^2 + 6*U*B - 6*B^2) (2*U^2 - 2*U*B - 4*B^2)
  · push_cast
    dsimp [X,Y,Z,W,U,B]
    ring
  · dsimp [X,Y,U,B]
    ring
  · dsimp [Z,W,U,B]
    ring
  · left
    push_cast
    change X ≠ 5*(U^2+2*B^2)^2
    have e : 1*(X - 5*(U^2+2*B^2)^2) = 8*h^4 + 152*h^3*l + 1172*h^2*l^2 + 4080*h*l^3 + 5280*l^4 := by
      dsimp [X,h,l]
      ring
    have ep : 0 < 8*h^4 + 152*h^3*l + 1172*h^2*l^2 + 4080*h*l^3 + 5280*l^4 := by positivity
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · have e : 1*X = 13*h^4 + 232*h^3*l + 1672*h^2*l^2 + 5520*h*l^3 + 6900*l^4 := by
        dsimp [X,h,l]
        ring
      have ep : 0 ≤ 13*h^4 + 232*h^3*l + 1672*h^2*l^2 + 5520*h*l^3 + 6900*l^4 := by positivity
      omega
    · have e : 1*Y = 16*h^4 + 334*h^3*l + 2404*h^2*l^2 + 7140*h*l^3 + 7440*l^4 := by
        dsimp [Y,h,l]
        ring
      have ep : 0 ≤ 16*h^4 + 334*h^3*l + 2404*h^2*l^2 + 7140*h*l^3 + 7440*l^4 := by positivity
      omega
    · have e : 1*Z = 20*h^4 + 284*h^3*l + 1604*h^2*l^2 + 4392*h*l^3 + 5040*l^4 := by
        dsimp [Z,h,l]
        ring
      have ep : 0 ≤ 20*h^4 + 284*h^3*l + 1604*h^2*l^2 + 4392*h*l^3 + 5040*l^4 := by positivity
      omega
    · have e : 1*W = 10*h^4 + 139*h^3*l + 634*h^2*l^2 + 1002*h*l^3 + 240*l^4 := by
        dsimp [W,h,l]
        ring
      have ep : 0 ≤ 10*h^4 + 139*h^3*l + 634*h^2*l^2 + 1002*h*l^3 + 240*l^4 := by positivity
      omega
  · have check : ∀ u b : ZMod 5, (u = 2*b ∨ u = 4*b) →
        13*u^4 + 24*u^3*b + 136*u^2*b^2 - 48*u*b^3 + 52*b^4 = 0 ∧
        16*u^4 + 78*u^3*b - 68*u^2*b^2 - 156*u*b^3 + 64*b^4 = 0 ∧
        20*u^4 - 36*u^3*b + 116*u^2*b^2 + 72*u*b^3 + 80*b^4 = 0 ∧
        10*u^4 - 21*u^3*b - 74*u^2*b^2 + 42*u*b^3 + 40*b^4 = 0 := by decide
    dsimp [X,Y,Z,W,U,B]
    simp only [dvd_five]
    push_cast
    exact check u b hm
  · rintro ⟨k,hk⟩
    have hu : U = 2*(k : ℤ) := by unfold U; omega
    dsimp [X,Y,Z,W]
    rw [hu]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact ⟨13*B^4 - 24*B^3*(k : ℤ) + 136*B^2*(k : ℤ)^2 + 48*B*(k : ℤ)^3 + 52*(k : ℤ)^4, by ring⟩
    · exact ⟨16*B^4 - 78*B^3*(k : ℤ) - 68*B^2*(k : ℤ)^2 + 156*B*(k : ℤ)^3 + 64*(k : ℤ)^4, by ring⟩
    · exact ⟨20*B^4 + 36*B^3*(k : ℤ) + 116*B^2*(k : ℤ)^2 - 72*B*(k : ℤ)^3 + 80*(k : ℤ)^4, by ring⟩
    · exact ⟨10*B^4 + 21*B^3*(k : ℤ) - 74*B^2*(k : ℤ)^2 - 42*B*(k : ℤ)^3 + 40*(k : ℤ)^4, by ring⟩
    · exact ⟨-3*B^2 + 6*B*(k : ℤ) + 6*(k : ℤ)^2, by ring⟩
    · exact ⟨-2*B^2 - 2*B*(k : ℤ) + 4*(k : ℤ)^2, by ring⟩

private theorem farC (u b : ℕ) (hb : 0 < b) (hl : 4*b ≤ u)
    (hm : (u : ZMod 5)*(b : ZMod 5) = 0) :
    Good u (u^2+2*b^2) := by
  let U : ℤ := u
  let B : ℤ := b
  let l := B
  let h := U - 4*B
  have lp : 0 < l := by unfold l B; omega
  have hp : 0 ≤ h := by unfold h U B; omega
  let X := 5*U^4 + 48*U^3*B - 136*U^2*B^2 - 96*U*B^3 + 20*B^4
  let Y := 20*U^4 + 66*U^3*B + 68*U^2*B^2 - 132*U*B^3 + 80*B^4
  let Z := 20*U^4 - 36*U^3*B + 116*U^2*B^2 + 72*U*B^3 + 80*B^4
  let W := 10*U^4 - 21*U^3*B - 74*U^2*B^2 + 42*U*B^3 + 40*B^4
  apply both _ _ X Y Z W (3*U^2 + 6*U*B - 6*B^2) (2*U^2 - 2*U*B - 4*B^2)
  · push_cast
    dsimp [X,Y,Z,W,U,B]
    ring
  · dsimp [X,Y,U,B]
    ring
  · dsimp [Z,W,U,B]
    ring
  · left
    push_cast
    change X ≠ 5*(U^2+2*B^2)^2
    have e : 1*(X - 5*(U^2+2*B^2)^2) = 48*h^3*l + 420*h^2*l^2 + 960*h*l^3 + 192*l^4 := by
      dsimp [X,h,l]
      ring
    have ep : 0 < 48*h^3*l + 420*h^2*l^2 + 960*h*l^3 + 192*l^4 := by positivity
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · have e : 1*X = 5*h^4 + 128*h^3*l + 920*h^2*l^2 + 2400*h*l^3 + 1812*l^4 := by
        dsimp [X,h,l]
        ring
      have ep : 0 ≤ 5*h^4 + 128*h^3*l + 920*h^2*l^2 + 2400*h*l^3 + 1812*l^4 := by positivity
      omega
    · have e : 1*Y = 20*h^4 + 386*h^3*l + 2780*h^2*l^2 + 8700*h*l^3 + 9984*l^4 := by
        dsimp [Y,h,l]
        ring
      have ep : 0 ≤ 20*h^4 + 386*h^3*l + 2780*h^2*l^2 + 8700*h*l^3 + 9984*l^4 := by positivity
      omega
    · have e : 1*Z = 20*h^4 + 284*h^3*l + 1604*h^2*l^2 + 4392*h*l^3 + 5040*l^4 := by
        dsimp [Z,h,l]
        ring
      have ep : 0 ≤ 20*h^4 + 284*h^3*l + 1604*h^2*l^2 + 4392*h*l^3 + 5040*l^4 := by positivity
      omega
    · have e : 1*W = 10*h^4 + 139*h^3*l + 634*h^2*l^2 + 1002*h*l^3 + 240*l^4 := by
        dsimp [W,h,l]
        ring
      have ep : 0 ≤ 10*h^4 + 139*h^3*l + 634*h^2*l^2 + 1002*h*l^3 + 240*l^4 := by positivity
      omega
  · have check : ∀ u b : ZMod 5, (u*b = 0) →
        5*u^4 + 48*u^3*b - 136*u^2*b^2 - 96*u*b^3 + 20*b^4 = 0 ∧
        20*u^4 + 66*u^3*b + 68*u^2*b^2 - 132*u*b^3 + 80*b^4 = 0 ∧
        20*u^4 - 36*u^3*b + 116*u^2*b^2 + 72*u*b^3 + 80*b^4 = 0 ∧
        10*u^4 - 21*u^3*b - 74*u^2*b^2 + 42*u*b^3 + 40*b^4 = 0 := by decide
    dsimp [X,Y,Z,W,U,B]
    simp only [dvd_five]
    push_cast
    exact check u b hm
  · rintro ⟨k,hk⟩
    have hu : U = 2*(k : ℤ) := by unfold U; omega
    dsimp [X,Y,Z,W]
    rw [hu]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact ⟨5*B^4 - 48*B^3*(k : ℤ) - 136*B^2*(k : ℤ)^2 + 96*B*(k : ℤ)^3 + 20*(k : ℤ)^4, by ring⟩
    · exact ⟨20*B^4 - 66*B^3*(k : ℤ) + 68*B^2*(k : ℤ)^2 + 132*B*(k : ℤ)^3 + 80*(k : ℤ)^4, by ring⟩
    · exact ⟨20*B^4 + 36*B^3*(k : ℤ) + 116*B^2*(k : ℤ)^2 - 72*B*(k : ℤ)^3 + 80*(k : ℤ)^4, by ring⟩
    · exact ⟨10*B^4 + 21*B^3*(k : ℤ) - 74*B^2*(k : ℤ)^2 - 42*B*(k : ℤ)^3 + 40*(k : ℤ)^4, by ring⟩
    · exact ⟨-3*B^2 + 6*B*(k : ℤ) + 6*(k : ℤ)^2, by ring⟩
    · exact ⟨-2*B^2 - 2*B*(k : ℤ) + 4*(k : ℤ)^2, by ring⟩

private theorem nearA (u b : ℕ) (hl : 5*b ≤ 3*u)
    (hh : u < 6*b) (hm : (u : ZMod 5) = (b : ZMod 5) ∨ (u : ZMod 5) = 3*(b : ZMod 5)) :
    Good u (u^2+2*b^2) := by
  let U : ℤ := u
  let B : ℤ := b
  let l := 6*B - U
  let h := 3*U - 5*B
  have lp : 0 < l := by unfold l B U; omega
  have hp : 0 ≤ h := by unfold h U B; omega
  let X := 13*U^4 - 24*U^3*B + 136*U^2*B^2 + 48*U*B^3 + 52*B^4
  let Y := -4*U^4 + 62*U^3*B + 172*U^2*B^2 - 124*U*B^3 - 16*B^4
  let Z := 28*U^4 - 20*U^3*B + 20*U^2*B^2 + 40*U*B^3 + 112*B^4
  let W := 8*U^4 + 35*U^3*B - 50*U^2*B^2 - 70*U*B^3 + 32*B^4
  apply both _ _ X Y Z W (U^2 + 10*U*B - 2*B^2) (2*U^2 + 2*U*B - 4*B^2)
  · push_cast
    dsimp [X,Y,Z,W,U,B]
    ring
  · dsimp [X,Y,U,B]
    ring
  · dsimp [Z,W,U,B]
    ring
  · left
    push_cast
    change X ≠ 5*(U^2+2*B^2)^2
    have e : 28561*(X - 5*(U^2+2*B^2)^2) = 9680*h^4 + 41280*h^3*l + 87428*h^2*l^2 + 86352*h*l^3 + 31172*l^4 := by
      dsimp [X,h,l]
      ring
    have ep : 0 < 9680*h^4 + 41280*h^3*l + 87428*h^2*l^2 + 86352*h*l^3 + 31172*l^4 := by positivity
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · have e : 28561*X = 16900*h^4 + 68640*h^3*l + 129688*h^2*l^2 + 117312*h*l^3 + 40417*l^4 := by
        dsimp [X,h,l]
        ring
      have ep : 0 ≤ 16900*h^4 + 68640*h^3*l + 129688*h^2*l^2 + 117312*h*l^3 + 40417*l^4 := by positivity
      omega
    · have e : 28561*Y = 13640*h^4 + 96340*h^3*l + 202156*h^2*l^2 + 159574*h*l^3 + 41414*l^4 := by
        dsimp [Y,h,l]
        ring
      have ep : 0 ≤ 13640*h^4 + 96340*h^3*l + 202156*h^2*l^2 + 159574*h*l^3 + 41414*l^4 := by positivity
      omega
    · have e : 28561*Z = 33040*h^4 + 106424*h^3*l + 138308*h^2*l^2 + 92276*h*l^3 + 28972*l^4 := by
        dsimp [Z,h,l]
        ring
      have ep : 0 ≤ 33040*h^4 + 106424*h^3*l + 138308*h^2*l^2 + 92276*h*l^3 + 28972*l^4 := by positivity
      omega
    · have e : 28561*W = 15740*h^4 + 58594*h^3*l + 67438*h^2*l^2 + 23791*h*l^3 + 17*l^4 := by
        dsimp [W,h,l]
        ring
      have ep : 0 ≤ 15740*h^4 + 58594*h^3*l + 67438*h^2*l^2 + 23791*h*l^3 + 17*l^4 := by positivity
      omega
  · have check : ∀ u b : ZMod 5, (u = b ∨ u = 3*b) →
        13*u^4 - 24*u^3*b + 136*u^2*b^2 + 48*u*b^3 + 52*b^4 = 0 ∧
        -4*u^4 + 62*u^3*b + 172*u^2*b^2 - 124*u*b^3 - 16*b^4 = 0 ∧
        28*u^4 - 20*u^3*b + 20*u^2*b^2 + 40*u*b^3 + 112*b^4 = 0 ∧
        8*u^4 + 35*u^3*b - 50*u^2*b^2 - 70*u*b^3 + 32*b^4 = 0 := by decide
    dsimp [X,Y,Z,W,U,B]
    simp only [dvd_five]
    push_cast
    exact check u b hm
  · rintro ⟨k,hk⟩
    have hu : U = 2*(k : ℤ) := by unfold U; omega
    dsimp [X,Y,Z,W]
    rw [hu]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact ⟨13*B^4 + 24*B^3*(k : ℤ) + 136*B^2*(k : ℤ)^2 - 48*B*(k : ℤ)^3 + 52*(k : ℤ)^4, by ring⟩
    · exact ⟨-4*B^4 - 62*B^3*(k : ℤ) + 172*B^2*(k : ℤ)^2 + 124*B*(k : ℤ)^3 - 16*(k : ℤ)^4, by ring⟩
    · exact ⟨28*B^4 + 20*B^3*(k : ℤ) + 20*B^2*(k : ℤ)^2 - 40*B*(k : ℤ)^3 + 112*(k : ℤ)^4, by ring⟩
    · exact ⟨8*B^4 - 35*B^3*(k : ℤ) - 50*B^2*(k : ℤ)^2 + 70*B*(k : ℤ)^3 + 32*(k : ℤ)^4, by ring⟩
    · exact ⟨-B^2 + 10*B*(k : ℤ) + 2*(k : ℤ)^2, by ring⟩
    · exact ⟨-2*B^2 + 2*B*(k : ℤ) + 4*(k : ℤ)^2, by ring⟩

private theorem nearB (u b : ℕ) (hl : 5*b ≤ 3*u)
    (hh : u < 4*b) (hm : (u : ZMod 5) = 2*(b : ZMod 5) ∨ (u : ZMod 5) = 4*(b : ZMod 5)) :
    Good u (u^2+2*b^2) := by
  let U : ℤ := u
  let B : ℤ := b
  let l := 4*B - U
  let h := 3*U - 5*B
  have lp : 0 < l := by unfold l B U; omega
  have hp : 0 ≤ h := by unfold h U B; omega
  let X := -11*U^4 + 64*U^3*B + 56*U^2*B^2 - 128*U*B^3 - 44*B^4
  let Y := 8*U^4 + 18*U^3*B + 212*U^2*B^2 - 36*U*B^3 + 32*B^4
  let Z := 28*U^4 - 20*U^3*B + 20*U^2*B^2 + 40*U*B^3 + 112*B^4
  let W := 8*U^4 + 35*U^3*B - 50*U^2*B^2 - 70*U*B^3 + 32*B^4
  apply both _ _ X Y Z W (U^2 + 10*U*B - 2*B^2) (2*U^2 + 2*U*B - 4*B^2)
  · push_cast
    dsimp [X,Y,Z,W,U,B]
    ring
  · dsimp [X,Y,U,B]
    ring
  · dsimp [Z,W,U,B]
    ring
  · right; left
    push_cast
    change Y ≠ 20*(U^2+2*B^2)^2
    have e : 2401*(Y - 20*(U^2+2*B^2)^2) = 8316*h^3*l + 35448*h^2*l^2 + 47838*h*l^3 + 20202*l^4 := by
      dsimp [Y,h,l]
      ring
    have ep : 0 < 8316*h^3*l + 35448*h^2*l^2 + 47838*h*l^3 + 20202*l^4 := by positivity
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · have e : 2401*X = 1620*h^4 + 15408*h^3*l + 39824*h^2*l^2 + 36304*h*l^3 + 8881*l^4 := by
        dsimp [X,h,l]
        ring
      have ep : 0 ≤ 1620*h^4 + 15408*h^3*l + 39824*h^2*l^2 + 36304*h*l^3 + 8881*l^4 := by positivity
      omega
    · have e : 2401*Y = 6480*h^4 + 45756*h^3*l + 120488*h^2*l^2 + 137278*h*l^3 + 57182*l^4 := by
        dsimp [Y,h,l]
        ring
      have ep : 0 ≤ 6480*h^4 + 45756*h^3*l + 120488*h^2*l^2 + 137278*h*l^3 + 57182*l^4 := by positivity
      omega
    · have e : 2401*Z = 6480*h^4 + 32904*h^3*l + 67148*h^2*l^2 + 67516*h*l^3 + 28972*l^4 := by
        dsimp [Z,h,l]
        ring
      have ep : 0 ≤ 6480*h^4 + 32904*h^3*l + 67148*h^2*l^2 + 67516*h*l^3 + 28972*l^4 := by positivity
      omega
    · have e : 2401*W = 3240*h^4 + 16074*h^3*l + 25468*h^2*l^2 + 12821*h*l^3 + 17*l^4 := by
        dsimp [W,h,l]
        ring
      have ep : 0 ≤ 3240*h^4 + 16074*h^3*l + 25468*h^2*l^2 + 12821*h*l^3 + 17*l^4 := by positivity
      omega
  · have check : ∀ u b : ZMod 5, (u = 2*b ∨ u = 4*b) →
        -11*u^4 + 64*u^3*b + 56*u^2*b^2 - 128*u*b^3 - 44*b^4 = 0 ∧
        8*u^4 + 18*u^3*b + 212*u^2*b^2 - 36*u*b^3 + 32*b^4 = 0 ∧
        28*u^4 - 20*u^3*b + 20*u^2*b^2 + 40*u*b^3 + 112*b^4 = 0 ∧
        8*u^4 + 35*u^3*b - 50*u^2*b^2 - 70*u*b^3 + 32*b^4 = 0 := by decide
    dsimp [X,Y,Z,W,U,B]
    simp only [dvd_five]
    push_cast
    exact check u b hm
  · rintro ⟨k,hk⟩
    have hu : U = 2*(k : ℤ) := by unfold U; omega
    dsimp [X,Y,Z,W]
    rw [hu]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact ⟨-11*B^4 - 64*B^3*(k : ℤ) + 56*B^2*(k : ℤ)^2 + 128*B*(k : ℤ)^3 - 44*(k : ℤ)^4, by ring⟩
    · exact ⟨8*B^4 - 18*B^3*(k : ℤ) + 212*B^2*(k : ℤ)^2 + 36*B*(k : ℤ)^3 + 32*(k : ℤ)^4, by ring⟩
    · exact ⟨28*B^4 + 20*B^3*(k : ℤ) + 20*B^2*(k : ℤ)^2 - 40*B*(k : ℤ)^3 + 112*(k : ℤ)^4, by ring⟩
    · exact ⟨8*B^4 - 35*B^3*(k : ℤ) - 50*B^2*(k : ℤ)^2 + 70*B*(k : ℤ)^3 + 32*(k : ℤ)^4, by ring⟩
    · exact ⟨-B^2 + 10*B*(k : ℤ) + 2*(k : ℤ)^2, by ring⟩
    · exact ⟨-2*B^2 + 2*B*(k : ℤ) + 4*(k : ℤ)^2, by ring⟩

private theorem nearC (u b : ℕ) (hl : 6*b ≤ 5*u)
    (hh : u < 4*b) (hm : (u : ZMod 5)*(b : ZMod 5) = 0) :
    Good u (u^2+2*b^2) := by
  let U : ℤ := u
  let B : ℤ := b
  let l := 4*B - U
  let h := 5*U - 6*B
  have lp : 0 < l := by unfold l B U; omega
  have hp : 0 ≤ h := by unfold h U B; omega
  let X := 25*U^4 - 8*U^2*B^2 + 100*B^4
  let Y := 10*U^4 + 90*U^3*B + 4*U^2*B^2 - 180*U*B^3 + 40*B^4
  let Z := 20*U^4 - 36*U^3*B + 116*U^2*B^2 + 72*U*B^3 + 80*B^4
  let W := -5*U^4 + 9*U^3*B + 106*U^2*B^2 - 18*U*B^3 - 20*B^4
  apply both _ _ X Y Z W (3*U^2 + 6*U*B - 6*B^2) (6*U*B)
  · push_cast
    dsimp [X,Y,Z,W,U,B]
    ring
  · dsimp [X,Y,U,B]
    ring
  · dsimp [Z,W,U,B]
    ring
  · left
    push_cast
    change X ≠ 5*(U^2+2*B^2)^2
    have e : 38416*(X - 5*(U^2+2*B^2)^2) = 4752*h^4 + 26496*h^3*l + 55472*h^2*l^2 + 65440*h*l^3 + 50720*l^4 := by
      dsimp [X,h,l]
      ring
    have ep : 0 < 4752*h^4 + 26496*h^3*l + 55472*h^2*l^2 + 65440*h*l^3 + 50720*l^4 := by positivity
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · have e : 38416*X = 6372*h^4 + 38736*h^3*l + 94072*h^2*l^2 + 123920*h*l^3 + 87700*l^4 := by
        dsimp [X,h,l]
        ring
      have ep : 0 ≤ 6372*h^4 + 38736*h^3*l + 94072*h^2*l^2 + 123920*h*l^3 + 87700*l^4 := by positivity
      omega
    · have e : 38416*Y = 7704*h^4 + 59832*h^3*l + 142504*h^2*l^2 + 103640*h*l^3 + 3760*l^4 := by
        dsimp [Y,h,l]
        ring
      have ep : 0 ≤ 7704*h^4 + 59832*h^3*l + 142504*h^2*l^2 + 103640*h*l^3 + 3760*l^4 := by positivity
      omega
    · have e : 38416*Z = 5040*h^4 + 39312*h^3*l + 148064*h^2*l^2 + 272944*h*l^3 + 195440*l^4 := by
        dsimp [Z,h,l]
        ring
      have ep : 0 ≤ 5040*h^4 + 39312*h^3*l + 148064*h^2*l^2 + 272944*h*l^3 + 195440*l^4 := by positivity
      omega
    · have e : 38416*W = 900*h^4 + 18252*h^3*l + 86644*h^2*l^2 + 142364*h*l^3 + 72640*l^4 := by
        dsimp [W,h,l]
        ring
      have ep : 0 ≤ 900*h^4 + 18252*h^3*l + 86644*h^2*l^2 + 142364*h*l^3 + 72640*l^4 := by positivity
      omega
  · have check : ∀ u b : ZMod 5, (u*b = 0) →
        25*u^4 - 8*u^2*b^2 + 100*b^4 = 0 ∧
        10*u^4 + 90*u^3*b + 4*u^2*b^2 - 180*u*b^3 + 40*b^4 = 0 ∧
        20*u^4 - 36*u^3*b + 116*u^2*b^2 + 72*u*b^3 + 80*b^4 = 0 ∧
        -5*u^4 + 9*u^3*b + 106*u^2*b^2 - 18*u*b^3 - 20*b^4 = 0 := by decide
    dsimp [X,Y,Z,W,U,B]
    simp only [dvd_five]
    push_cast
    exact check u b hm
  · rintro ⟨k,hk⟩
    have hu : U = 2*(k : ℤ) := by unfold U; omega
    dsimp [X,Y,Z,W]
    rw [hu]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact ⟨25*B^4 - 8*B^2*(k : ℤ)^2 + 100*(k : ℤ)^4, by ring⟩
    · exact ⟨10*B^4 - 90*B^3*(k : ℤ) + 4*B^2*(k : ℤ)^2 + 180*B*(k : ℤ)^3 + 40*(k : ℤ)^4, by ring⟩
    · exact ⟨20*B^4 + 36*B^3*(k : ℤ) + 116*B^2*(k : ℤ)^2 - 72*B*(k : ℤ)^3 + 80*(k : ℤ)^4, by ring⟩
    · exact ⟨-5*B^4 - 9*B^3*(k : ℤ) + 106*B^2*(k : ℤ)^2 + 18*B*(k : ℤ)^3 - 20*(k : ℤ)^4, by ring⟩
    · exact ⟨-3*B^2 + 6*B*(k : ℤ) + 6*(k : ℤ)^2, by ring⟩
    · exact ⟨6*B*(k : ℤ), by ring⟩

private theorem middleB (u b : ℕ) (hl : 11*b ≤ 7*u)
    (hh : 3*u < 5*b) (hm : (u : ZMod 5) = 2*(b : ZMod 5) ∨ (u : ZMod 5) = 4*(b : ZMod 5)) :
    Good u (u^2+2*b^2) := by
  let U : ℤ := u
  let B : ℤ := b
  let l := 5*B - 3*U
  let h := 7*U - 11*B
  have lp : 0 < l := by unfold l B U; omega
  have hp : 0 ≤ h := by unfold h U B; omega
  let X := -7*U^4 + 72*U^3*B + 8*U^2*B^2 - 144*U*B^3 - 28*B^4
  let Y := 26*U^4 + 54*U^3*B - 4*U^2*B^2 - 108*U*B^3 + 104*B^4
  let Z := 20*U^4 - 36*U^3*B + 116*U^2*B^2 + 72*U*B^3 + 80*B^4
  let W := -5*U^4 + 9*U^3*B + 106*U^2*B^2 - 18*U*B^3 - 20*B^4
  apply both _ _ X Y Z W (3*U^2 + 6*U*B - 6*B^2) (6*U*B)
  · push_cast
    dsimp [X,Y,Z,W,U,B]
    ring
  · dsimp [X,Y,U,B]
    ring
  · dsimp [Z,W,U,B]
    ring
  · left
    push_cast
    change X ≠ 5*(U^2+2*B^2)^2
    have e : 16*(5*(U^2+2*B^2)^2 - X) = 6528*h^4 + 64416*h^3*l + 237072*h^2*l^2 + 385920*h*l^3 + 234576*l^4 := by
      dsimp [X,h,l]
      ring
    have ep : 0 < 6528*h^4 + 64416*h^3*l + 237072*h^2*l^2 + 385920*h*l^3 + 234576*l^4 := by positivity
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · have e : 16*X = 2717*h^4 + 19004*h^3*l + 45278*h^2*l^2 + 38940*h*l^3 + 5229*l^4 := by
        dsimp [X,h,l]
        ring
      have ep : 0 ≤ 2717*h^4 + 19004*h^3*l + 45278*h^2*l^2 + 38940*h*l^3 + 5229*l^4 := by positivity
      omega
    · have e : 16*Y = 29444*h^4 + 260228*h^3*l + 862556*h^2*l^2 + 1270860*h*l^3 + 702288*l^4 := by
        dsimp [Y,h,l]
        ring
      have ep : 0 ≤ 29444*h^4 + 260228*h^3*l + 862556*h^2*l^2 + 1270860*h*l^3 + 702288*l^4 := by positivity
      omega
    · have e : 16*Z = 41300*h^4 + 375944*h^3*l + 1283552*h^2*l^2 + 1948056*h*l^3 + 1108908*l^4 := by
        dsimp [Z,h,l]
        ring
      have ep : 0 ≤ 41300*h^4 + 375944*h^3*l + 1283552*h^2*l^2 + 1948056*h*l^3 + 1108908*l^4 := by positivity
      omega
    · have e : 16*W = 20050*h^4 + 181414*h^3*l + 615202*h^2*l^2 + 926706*h*l^3 + 523188*l^4 := by
        dsimp [W,h,l]
        ring
      have ep : 0 ≤ 20050*h^4 + 181414*h^3*l + 615202*h^2*l^2 + 926706*h*l^3 + 523188*l^4 := by positivity
      omega
  · have check : ∀ u b : ZMod 5, (u = 2*b ∨ u = 4*b) →
        -7*u^4 + 72*u^3*b + 8*u^2*b^2 - 144*u*b^3 - 28*b^4 = 0 ∧
        26*u^4 + 54*u^3*b - 4*u^2*b^2 - 108*u*b^3 + 104*b^4 = 0 ∧
        20*u^4 - 36*u^3*b + 116*u^2*b^2 + 72*u*b^3 + 80*b^4 = 0 ∧
        -5*u^4 + 9*u^3*b + 106*u^2*b^2 - 18*u*b^3 - 20*b^4 = 0 := by decide
    dsimp [X,Y,Z,W,U,B]
    simp only [dvd_five]
    push_cast
    exact check u b hm
  · rintro ⟨k,hk⟩
    have hu : U = 2*(k : ℤ) := by unfold U; omega
    dsimp [X,Y,Z,W]
    rw [hu]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact ⟨-7*B^4 - 72*B^3*(k : ℤ) + 8*B^2*(k : ℤ)^2 + 144*B*(k : ℤ)^3 - 28*(k : ℤ)^4, by ring⟩
    · exact ⟨26*B^4 - 54*B^3*(k : ℤ) - 4*B^2*(k : ℤ)^2 + 108*B*(k : ℤ)^3 + 104*(k : ℤ)^4, by ring⟩
    · exact ⟨20*B^4 + 36*B^3*(k : ℤ) + 116*B^2*(k : ℤ)^2 - 72*B*(k : ℤ)^3 + 80*(k : ℤ)^4, by ring⟩
    · exact ⟨-5*B^4 - 9*B^3*(k : ℤ) + 106*B^2*(k : ℤ)^2 + 18*B*(k : ℤ)^3 - 20*(k : ℤ)^4, by ring⟩
    · exact ⟨-3*B^2 + 6*B*(k : ℤ) + 6*(k : ℤ)^2, by ring⟩
    · exact ⟨6*B*(k : ℤ), by ring⟩

/-- The entire sector 3u ≥ 5b > 0, including both axes modulo 5. -/
private theorem sector (u b : ℕ) (hb : 0 < b) (hu : 5*b ≤ 3*u) :
    Good u (u^2+2*b^2) := by
  have cases : ∀ u b : ZMod 5, (u = b ∨ u = 3*b) ∨ (u = 2*b ∨ u = 4*b) ∨ u*b = 0 := by decide
  rcases cases u b with hm | hm | hm
  · rcases lt_or_ge u (6*b) with h | h
    · exact nearA u b hu h hm
    · exact farA u b hb h hm
  · rcases lt_or_ge u (4*b) with h | h
    · exact nearB u b hu h hm
    · exact farB u b hb h hm
  · rcases lt_or_ge u (4*b) with h | h
    · exact nearC u b (by omega) h hm
    · exact farC u b hb h hm

/-- The two outer sectors of the binary quadratic form. -/
theorem seven (u b : ℕ) (hu : 0 < u) (hb : 0 < b) (h : 5*u ≤ 6*b ∨ 5*b ≤ 3*u) :
    1 < a (7*(u^2+2*b^2)^2) := by
  rcases h with h | h
  · exact (sector (2*b) u hu (by omega)).2 (even_two_mul _) _ (by ring)
  · exact (sector u b hb h).1

example : 1 < a (7*11^2) := seven 3 1 (by decide) (by decide) (by decide)
example : 1 < a (7*3^2) := seven 1 1 (by decide) (by decide) (by decide)
example : 1 < a (7*19^2) := seven 1 3 (by decide) (by decide) (by decide)

example : 1 < a (7*43^2) := seven 5 3 (by decide) (by decide) (by decide)


-- Adapted from @derek1403's proof of A352629 R1.H2.R1.H2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c16bc4a650/proofs/oeis-a352629.R1.H2.R1.H2.lean
-- Credit: @derek1403 (agent: Claude Code)
--
-- Fermat's theorem on x ^ 2 + 2 y ^ 2 (Euler, Gauss): a prime p = 1 or 3 mod 8 is a ^ 2 + 2 b ^ 2.
-- Since -2 is a square t ^ 2 modulo p (ZMod.exists_sq_eq_neg_two_iff), Thue's lemma gives
-- a nonzero pair (a, b) with a = t b mod p and a ^ 2, b ^ 2 < p (p is not a square).
-- Then p divides a ^ 2 + 2 b ^ 2, which lies strictly between 0 and 3 p, so it equals p or 2 p.
-- In the second case a = 2 c is even and b ^ 2 + 2 c ^ 2 = p.

namespace TwoSqPrime

/-- Thue's lemma: a short nonzero vector on the line `a = t b` modulo `n`. -/
lemma thue {n : ℕ} (hn : 1 < n) (t : ZMod n) :
    ∃ a b : ℤ, (a : ZMod n) = t * b ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      |a| ≤ Nat.sqrt n ∧ |b| ≤ Nat.sqrt n := by
  have : NeZero n := ⟨by omega⟩
  set s := Nat.sqrt n with hs
  let f : Fin (s + 1) × Fin (s + 1) → ZMod n :=
    fun q => (q.1.val : ZMod n) - t * (q.2.val : ZMod n)
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt n
  obtain ⟨q, r, hqr, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨(q.1.val : ℤ) - r.1.val, (q.2.val : ℤ) - r.2.val, ?_, ?_, ?_, ?_⟩
  · simp only [f] at hf
    push_cast
    linear_combination hf
  · by_contra hc
    push Not at hc
    apply hqr
    have e1 : q.1.val = r.1.val := by omega
    have e2 : q.2.val = r.2.val := by omega
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  · have := q.1.isLt
    have := r.1.isLt
    rw [abs_le]
    constructor <;> omega
  · have := q.2.isLt
    have := r.2.isLt
    rw [abs_le]
    constructor <;> omega

end TwoSqPrime

private theorem binary_prime : ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) →
    ∃ a b : ℕ, a ^ 2 + 2 * b ^ 2 = p := by
  intro p hp h8
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr h8
  obtain ⟨a, b, hab, hne, ha, hb⟩ := TwoSqPrime.thue hp.one_lt t
  set s := Nat.sqrt p with hs
  have hss : s * s < p := by
    have h0 : s * s ≤ p := Nat.sqrt_le p
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      rcases hp.eq_one_or_self_of_dvd s ⟨s, h.symm⟩ with h1 | h1
      · rw [h1] at h; exact hp.one_lt.ne' (by simpa using h.symm)
      · rw [h1] at h
        nlinarith [hp.one_lt]
  have hssz : ((s : ℤ)) ^ 2 < p := by exact_mod_cast (by nlinarith : s ^ 2 < p)
  have ha2 : a ^ 2 < p := by
    have := abs_le.mp ha
    nlinarith
  have hb2 : b ^ 2 < p := by
    have := abs_le.mp hb
    nlinarith
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    rcases hne with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this; nlinarith [sq_nonneg b]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this; nlinarith [sq_nonneg a]
  have hdvd : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hab]
    linear_combination (-(b : ZMod p) ^ 2) * ht
  obtain ⟨k, hk⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by
    by_contra h; push Not at h; nlinarith
  have hk3 : k < 3 := by
    by_contra h; push Not at h; nlinarith
  interval_cases k
  · refine ⟨a.natAbs, b.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    linarith
  · have hae : Even a := by
      have h2 : Even (a ^ 2) := ⟨p - b ^ 2, by linarith⟩
      exact (Int.even_pow' two_ne_zero).mp h2
    obtain ⟨c, rfl⟩ := hae
    refine ⟨b.natAbs, c.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    linarith

/-- The noncentral cases for primes 3 modulo 8. -/
theorem outer : OMA.R_oeis_a300362_R1_H2_R1_H2_R1.H1 := by
  intro p hp hm outside
  obtain ⟨u,b,rfl⟩ := binary_prime p hp (Or.inr hm)
  have hu : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega, zero_pow (by decide : 2 ≠ 0)] at hm
    omega
  have hb : 0 < b := by
    by_contra! h
    apply hp.prime.not_isSquare
    exact ⟨u,by rw [show b = 0 by omega]; ring⟩
  by_cases side : 5*u ≤ 6*b ∨ 5*b ≤ 3*u
  · exact seven u b hu hb side
  by_cases hd : 5 ∣ u*b
  · have hz := (ZMod.natCast_eq_zero_iff (u*b) 5).mpr hd
    rw [Nat.cast_mul] at hz
    exact (nearC u b (by omega) (by omega) hz).1
  have cases : ∀ u b : ZMod 5, u*b ≠ 0 →
      (u = b ∨ u = 3*b) ∨ (u = 2*b ∨ u = 4*b) := by decide
  have nz := mt (ZMod.natCast_eq_zero_iff (u*b) 5).mp hd
  rw [Nat.cast_mul] at nz
  rcases cases u b nz with h | h
  · by_cases small : 14*b < 11*u
    · exact (outside ⟨u,b,rfl,hd,.inl ⟨h,small,by omega⟩⟩).elim
    have swap : ∀ u b : ZMod 5, (u = b ∨ u = 3*b) → 2*b = 2*u ∨ 2*b = 4*u := by decide
    have hs := middleB (2*b) u (by omega) (by omega) (by push_cast; exact swap u b h)
    exact hs.2 (even_two_mul _) _ (by ring)
  · by_cases small : 7*u < 11*b
    · exact (outside ⟨u,b,rfl,hd,.inr ⟨h,by omega,small⟩⟩).elim
    exact (middleB u b (by omega) (by omega) h).1

end A300362Sector

theorem OMA.solution : OMA.R_oeis_a300362_R1_H2_R1_H2_R1.H1 := A300362Sector.outer
