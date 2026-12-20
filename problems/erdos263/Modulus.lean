import Expansion

/-! A shrinking modulus for a variable word. This concerns exact division
over the integers, independently of positivity and tracking. -/
namespace Modulus263
open Expansion263 ReducedSeries263

def factor (u p : ℕ) := p / Nat.gcd u p

def modulus (X : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => factor (X n) (X (n+1)) * modulus X (n+1) k

def edge (u p t : ℕ) (x y : ℤ) := (x+y)*p = x^2*u+t

def survives (X : ℕ → ℕ) (n : ℕ) : ℕ → ℤ → Prop
  | 0, _ => True
  | k+1, x => ∃ y, edge (X n) (X (n+1)) (X (n+2)) x y ∧ survives X (n+1) k y

theorem clear (u p : ℕ) :
    factor u p * u = p * (u / Nat.gcd u p) := by
  let g := Nat.gcd u p
  have a : u/g*g = u := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have f : p/g*g = p := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  change p/g*u = p*(u/g)
  calc
    _ = p/g*(u/g*g) := by rw [a]
    _ = p/g*g*(u/g) := by ring
    _ = _ := by rw [f]

theorem liftStep (u p t M : ℕ) (x y z : ℤ) (e : edge u p t x y)
    (cong : ((factor u p:ℤ)*M) ∣ z-x) :
    ∃ w, edge u p t z w ∧ (M:ℤ) ∣ w-y := by
  obtain ⟨j,hj⟩ := cong
  let a := (u / Nat.gcd u p : ℕ)
  let r := j*((z+x)*a-factor u p)
  have eq : (factor u p:ℤ)*u = p*(a:ℤ) := by exact_mod_cast clear u p
  refine ⟨y+M*r,?_,r,by ring⟩
  unfold edge at *
  unfold r
  linear_combination e + ((p:ℤ)-(z+x)*u)*hj - (M:ℤ)*j*(z+x)*eq

theorem move (X : ℕ → ℕ) (k n : ℕ) (x z : ℤ)
    (cong : (modulus X n k:ℤ) ∣ z-x) (hx : survives X n k x) : survives X n k z := by
  induction k generalizing n x z with
  | zero => trivial
  | succ k ih =>
    rw [modulus,Nat.cast_mul] at cong
    obtain ⟨y,e,hy⟩ := hx
    obtain ⟨w,f,d⟩ := liftStep _ _ _ _ x y z e cong
    exact ⟨w,f,ih _ y w d hy⟩

theorem equivalence (X : ℕ → ℕ) (k n : ℕ) (x z : ℤ)
    (cong : (modulus X n k:ℤ) ∣ z-x) :
    survives X n k x ↔ survives X n k z := by
  exact ⟨move X k n x z cong,move X k n z x (by simpa using dvd_neg.mpr cong)⟩

theorem exactPath (b X : ℕ → ℕ) (n k : ℕ) (h : follows b X n k) :
    survives X n k (b n) := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih =>
    refine ⟨b (n+1),?_,ih (n+1) ⟨fun i l r => h.1 i (by omega) (by omega),
      fun i l r => h.2 i (by omega) (by omega)⟩⟩
    unfold edge
    exact_mod_cast (h.2 n le_rfl (by omega)).2.2.2.2.2

theorem uniqueClass (b d X : ℕ → ℕ) (n k : ℕ)
    (h : follows b X n k) (g : follows d X n k)
    (late : ∀ i ≥ n, 18 ≤ A i)
    (slow : ∀ i, n ≤ i → i < n+k → 8*X (i+1) ≤ 9*X i)
    (cong : (modulus X n k:ℤ) ∣ (d n:ℤ)-b n)
    (long : A n/4 < (3/2:ℝ)^k * modulus X n k) : d n = b n := by
  by_contra ne
  have nz : 0 < ((d n:ℤ)-b n).natAbs := Int.natAbs_pos.mpr
    (sub_ne_zero.mpr (by exact_mod_cast ne))
  have small := Nat.le_of_dvd nz (Int.natAbs_dvd_natAbs.mpr cong)
  have dist : (modulus X n k:ℝ) ≤ |(d n:ℝ)-b n| := by
    have v : (modulus X n k:ℤ) ≤ |(d n:ℤ)-b n| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (show modulus X n k ≤ ((d n:ℤ)-b n).natAbs by simpa using small)
    exact_mod_cast v
  exact long.not_ge ((mul_le_mul_of_nonneg_left dist (by positivity)).trans
    (width b d X n k h g late slow))

#print axioms liftStep
#print axioms equivalence
#print axioms exactPath
#print axioms uniqueClass
end Modulus263
