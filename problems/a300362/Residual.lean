import OMAReductions.R_oeis_a300362_R1
import Mathlib

/-! A sum of two squares criterion with independently varying roots. -/
namespace A300362Residual
open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

private lemma coords (A u : ℕ) (bound : 4*u ≤ A)
    (res : u % 5 = A % 5 ∨ (u+A) % 5 = 0) :
    ∃ x y : ℕ, x+2*y = A ∧ 5*(x^2+y^2) = A^2+4*u^2 := by
  by_cases h : u % 5 = A % 5
  · have ex : ∃ x y : ℕ, 5*x = A+4*u ∧ 5*y+2*u = 2*A :=
      ⟨(A+4*u)/5,(2*A-2*u)/5,by omega,by omega⟩
    obtain ⟨x,y,hx,hy⟩ := ex
    refine ⟨x,y,by omega,?_⟩
    nlinarith only [congrArg (fun z : ℕ => z^2) hx,
      congrArg (fun z : ℕ => z^2) hy,congrArg (fun z : ℕ => z*u) hy]
  have ex : ∃ x y : ℕ, 5*x+4*u = A ∧ 5*y = 2*A+2*u :=
    ⟨(A-4*u)/5,(2*A+2*u)/5,by omega,by omega⟩
  obtain ⟨x,y,hx,hy⟩ := ex
  refine ⟨x,y,by omega,?_⟩
  nlinarith only [congrArg (fun z : ℕ => z^2) hx,
    congrArg (fun z : ℕ => z^2) hy,congrArg (fun z : ℕ => z*u) hx]

private lemma oriented (n h k u v : ℕ) (hv : 0 < v) (bk : 5 ∣ 3*k^2)
    (bu : 4*u ≤ h^2) (bv : 4*v ≤ 3*k^2)
    (hu : u % 5 = h^2 % 5 ∨ (u+h^2) % 5 = 0) (dv : 5 ∣ v)
    (eq : (h^2)^2+(3*k^2)^2+4*(u^2+v^2) = 5*n^2) : 1 < a n := by
  obtain ⟨x,y,xy,norm⟩ := coords _ _ bu hu
  obtain ⟨B,hB⟩ := bk
  obtain ⟨V,hV⟩ := dv
  let z := B+4*V
  let w := 2*(B-V)
  let Z := B-4*V
  let W := 2*(B+V)
  have ne : z ≠ Z := by unfold z Z; omega
  have nz : 5*(z^2+w^2) = (3*k^2)^2+4*v^2 := by
    rw [hB,hV]
    unfold z w
    have := Nat.sub_add_cancel (by omega : V ≤ B)
    nlinarith only [congrArg (fun r : ℕ => r^2) this,congrArg (fun r : ℕ => r*V) this]
  have nZ : 5*(Z^2+W^2) = (3*k^2)^2+4*v^2 := by
    rw [hB,hV]
    unfold Z W
    have := Nat.sub_add_cancel (by omega : 4*V ≤ B)
    nlinarith only [congrArg (fun r : ℕ => r^2) this,congrArg (fun r : ℕ => r*V) this]
  rw [pow_two h] at xy
  apply (Set.one_lt_ncard (finite_reps _)).mpr
  refine ⟨(x,y,z,w),?_,(x,y,Z,W),?_,by simp [ne]⟩
  · have e : z + 2*w = 3*(k*k) := by rw [← pow_two]; unfold z w; omega
    refine ⟨?_,⟨h,xy⟩,⟨_,e⟩,⟨k,?_⟩,⟨B-V,two_mul _⟩⟩
    · change x^2+y^2+z^2+w^2 = n^2
      nlinarith only [norm,nz,eq]
    · change (z+2*w)/3 = _
      rw [e,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  · have e : Z + 2*W = 3*(k*k) := by rw [← pow_two]; unfold Z W; omega
    refine ⟨?_,⟨h,xy⟩,⟨_,e⟩,⟨k,?_⟩,⟨B+V,two_mul _⟩⟩
    · change x^2+y^2+Z^2+W^2 = n^2
      nlinarith only [norm,nZ,eq]
    · change (Z+2*W)/3 = _
      rw [e,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

theorem pair (n h k u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (unit : ¬ 5 ∣ h) (five : 5 ∣ k)
    (small : 4*(u^2+v^2)*4 ≤ min ((h^2)^2) ((3*k^2)^2))
    (eq : (h^2)^2+(3*k^2)^2+4*(u^2+v^2) = 5*n^2) : 1 < a n := by
  have check : ∀ a b c : ZMod 5, a ≠ 0 → (a^2)^2+4*(b^2+c^2) = 0 →
      (c = 0 ∧ (b = a^2 ∨ b+a^2 = 0)) ∨ (b = 0 ∧ (c = a^2 ∨ c+a^2 = 0)) := by decide
  have he := congrArg (Nat.cast : ℕ → ZMod 5) eq
  push_cast at he
  have hz : (5 : ZMod 5) = 0 := by decide
  have kk : (k : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff k 5).mpr five
  rw [kk,hz] at he
  simp at he
  have hh : (h : ZMod 5) ≠ 0 := mt (ZMod.natCast_eq_zero_iff h 5).mp unit
  have cases' := check h u v hh he
  have cv (b : ℕ) (e : (b : ZMod 5) = h^2 ∨ (b : ZMod 5)+h^2 = 0) :
      b%5 = h^2%5 ∨ (b+h^2)%5 = 0 := by
    rcases e with e|e
    · left; exact (ZMod.natCast_eq_natCast_iff _ _ 5).mp (by push_cast; exact e)
    · right; exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 5).mp (by push_cast; exact e))
  have bk : 5 ∣ 3*k^2 := dvd_mul_of_dvd_right (dvd_pow five (by decide : 2 ≠ 0)) 3
  obtain ⟨s,t⟩ := le_min_iff.mp small
  rcases cases' with ⟨dv,r⟩|⟨du,r⟩
  · exact oriented n h k u v hv bk (by nlinarith) (by nlinarith) (cv u r)
      ((ZMod.natCast_eq_zero_iff v 5).mp dv) eq
  · rw [add_comm (u^2) (v^2)] at eq
    exact oriented n h k v u hu bk (by nlinarith) (by nlinarith) (cv v r)
      ((ZMod.natCast_eq_zero_iff u 5).mp du) eq

#print axioms pair
end A300362Residual
