import FixedPower
import HalfHistory

/-! All orders of the normalized squaring defect have a nonzero primitive residue. -/
namespace DefectTower263
open Seed263 HalfHistory263 FixedPower263

def E (b X : ℕ → ℕ) (s k : ℕ) : ℤ :=
  nearest b X s (k+1) - nearest b X s k ^ 2

def T (b X : ℕ → ℕ) (s : ℕ) : ℕ → ℕ → ℤ
  | 0, k => 4*E b X s k
  | r+1, k => T b X s r (k+1) - T b X s r k ^ 2

def B (X : ℕ → ℕ) (s k : ℕ) : ℕ := 2*weight X s k*content X (s+k)
def right (X : ℕ → ℕ) (i : ℕ) := X (i+1)/content X i

variable {b X : ℕ → ℕ} {n s : ℕ} (p : path b X n)
include p

theorem primitive (ns : n ≤ s) (k : ℕ) :
    1 < red X (s+k) ∧ (red X (s+k)).Coprime (right X (s+k)) := by
  let i := s+k
  have h := (p (i+1)).1.2 i (by unfold i; omega) (by omega)
  have g : 0 < content X i := Nat.gcd_pos_of_pos_left _ h.1
  refine ⟨?_,Nat.coprime_div_gcd_div_gcd g⟩
  have a : red X i * content X i = X i := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have c : right X i * content X i = X (i+1) := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  obtain ⟨ne,l,u⟩ := (p i).2.2.2 i (by unfold i; omega) (by omega)
  change 1 < red X i
  by_contra! hle
  have := Nat.mul_le_mul_right (content X i) hle
  have px := h.1
  have py := h.2.1
  rcases le_or_gt (right X i) 1 with q|q
  · rcases Nat.eq_zero_or_pos (right X i) with e|e
    · rw [e,zero_mul] at c; omega
    rw [show right X i = 1 by omega,one_mul] at c
    have := Nat.le_of_dvd px (show content X i ∣ X i from Nat.gcd_dvd_left _ _)
    omega
  have := Nat.mul_le_mul_right (content X i) (show 2 ≤ right X i from q)
  omega

theorem step (ns : n ≤ s) (k : ℕ) :
    ∃ c : ℕ, B X s (k+1) = B X s k ^ 2 * (red X (s+k)*c) := by
  have h := (p (s+k+1)).1.2 (s+k) (by omega) (by omega)
  obtain ⟨c,e⟩ := SignedSeed263.nested h
  have a : red X (s+k)*content X (s+k) = X (s+k) :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  refine ⟨c,?_⟩
  unfold B
  rw [weight,← Nat.add_assoc,show content X (s+k+1) = content X (s+k)*c from e]
  rw [← a]
  ring

theorem residue (ns : n ≤ s) (late : 2 ≤ s) (r k : ℕ) :
    ∃ z : ℤ, T b X s r k = (B X s k:ℤ)^(2^(r+1))*z ∧
      (red X (s+k):ℤ) ∣ z + (right X (s+k):ℤ)^(2^(r+1)) := by
  induction r generalizing k with
  | zero =>
    have h := (p (s+k+1)).1.2 (s+k) (by omega) (by omega)
    obtain ⟨v,hv⟩ := SignedSeed263.row h
    let u := red X (s+k)
    let y := right X (s+k)
    let g := content X (s+k)
    have a : (X (s+k):ℤ) = g*(u:ℤ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have c : (X (s+k+1):ℤ) = g*(y:ℤ) := by exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have f : (X (s+k+2):ℤ) = g*(v:ℤ) := by exact_mod_cast hv
    refine ⟨2*(u:ℤ)*v-(y:ℤ)^2,?_,2*(v:ℤ),?_⟩
    · rw [T,E,defect p ns late,add_sub_cancel_left,B,a,c,f]
      push_cast
      change _ = (2 * (weight X s k:ℤ) * (g:ℤ))^_ * _
      ring
    · change _ + (y:ℤ)^2 = (u:ℤ)*_
      ring
  | succ r ih =>
    obtain ⟨z,e,t,ht⟩ := ih k
    obtain ⟨w,f,_⟩ := ih (k+1)
    obtain ⟨c,ec⟩ := step p ns k
    let u := (red X (s+k):ℤ)
    let y := (right X (s+k):ℤ)
    let d := 2^(r+1)
    refine ⟨(u*c)^d*w-z^2,?_,?_⟩
    · rw [T,e,f,ec,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,pow_succ (2:ℕ) (r+1)]
      unfold u d
      rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm 2 (2^(r+1))]
      ring
    rw [pow_succ (2:ℕ) (r+1),pow_mul]
    change u ∣ (u*c)^d*w-z^2+(y^d)^2
    have dv : u ∣ (u*c)^d*w := dvd_mul_of_dvd_left
      (dvd_pow (dvd_mul_right _ _) (by unfold d; positivity)) _
    rw [show (u*c)^d*w-z^2+(y^d)^2 = (u*c)^d*w+(z+y^d)*(y^d-z) by ring]
    exact dvd_add dv (dvd_mul_of_dvd_left ⟨t,ht⟩ _)

theorem lower (ns : n ≤ s) (late : 2 ≤ s) (r k : ℕ) :
    B X s k ^ (2^(r+1)) ≤ (T b X s r k).natAbs := by
  obtain ⟨z,e,h⟩ := residue p ns late r k
  obtain ⟨u,cp⟩ := primitive p ns k
  have nz : z ≠ 0 := by
    intro eq
    rw [eq,zero_add] at h
    have dv : red X (s+k) ∣ right X (s+k) ^ (2^(r+1)) := by exact_mod_cast h
    have := (cp.pow_right (2^(r+1))).gcd_eq_one
    rw [Nat.gcd_eq_left dv] at this
    omega
  rw [e,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr nz)

#print axioms primitive
#print axioms step
#print axioms residue
#print axioms lower
end DefectTower263
