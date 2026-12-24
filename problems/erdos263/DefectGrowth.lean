import DefectLimit

/-! The first iterated defect eventually dominates every fixed multiple of the input. -/
namespace DefectGrowth263
open Seed263 Radical263 FixedPower263 DefectTower263 HalfHistory263

variable {b X : ℕ → ℕ} {n s : ℕ} (p : path b X n)
include p

theorem growth (ns : n ≤ s) (k : ℕ) :
    (k+1)*X (s+k)^2 ≤ (weight X s k)^2*X s^2 := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    have h := (p (s+k)).2.2.2 (s+k) (by omega) (by omega)
    have a : X (s+k+1)^2 ≤ 2*X (s+k)^2 := by
      nlinarith [Nat.pow_le_pow_left h.2.2 2]
    have x := ((p (s+k+1)).1.2 (s+k) (by omega) (by omega)).1
    have w : 0 < weight X s k := by
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e] at ih
      simp [x.ne'] at ih
    have q : 2*weight X s k ≤ weight X s (k+1) := by
      rw [weight]
      calc
        _ ≤ 2*weight X s k^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
        _ ≤ 2*weight X s k^2 * X (s+k) := Nat.le_mul_of_pos_right _ x
        _ = _ := by ring
    rw [← Nat.add_assoc]
    calc
      _ ≤ (2*(k+1))*(2*X (s+k)^2) := Nat.mul_le_mul (by omega) a
      _ = 4*((k+1)*X (s+k)^2) := by ring
      _ ≤ 4*((weight X s k)^2*X s^2) := Nat.mul_le_mul_left _ ih
      _ = (2*weight X s k)^2*X s^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left q 2)

theorem separate (ns : n ≤ s) (late : 2 ≤ s) (k : ℕ) :
    (k+1)*(T b X s 0 k).natAbs ≤ X s^2*(T b X s 1 k).natAbs := by
  have h := data p (i := s+k) (by omega) (by omega)
  have f := (gap h (data p (by omega) (by omega))).2
  have up : (T b X s 0 k).natAbs ≤ 16*weight X s k^2*X (s+k)^2 := by
    have pos : 0 < T b X s 0 k := by
      rw [T,E]
      exact mul_pos (by decide) (sub_pos.mpr (positive p ns late k))
    have z : 2*(X (s+k):ℤ)*X (s+k+2)-(X (s+k+1):ℤ)^2 ≤ 4*(X (s+k):ℤ)^2 := by
      have g : 4*(X (s+k):ℤ)*X (s+k+2) ≤ 6*(X (s+k):ℤ)^2 := by exact_mod_cast f
      nlinarith
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs,abs_of_pos pos,T,E,defect p ns late,add_sub_cancel_left]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left z (sq_nonneg (weight X s k:ℤ))]
  have x := ((p (s+k+1)).1.2 (s+k) (by omega) (by omega)).1
  have g : 0 < content X (s+k) := Nat.gcd_pos_of_pos_left _ x
  have l : (2*weight X s k)^4 ≤ (T b X s 1 k).natAbs :=
    le_trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ g) 4) (lower p ns late 1 k)
  calc
    _ ≤ (k+1)*(16*weight X s k^2*X (s+k)^2) := Nat.mul_le_mul_left _ up
    _ = 16*weight X s k^2*((k+1)*X (s+k)^2) := by ring
    _ ≤ 16*weight X s k^2*(weight X s k^2*X s^2) := Nat.mul_le_mul_left _ (growth p ns k)
    _ = X s^2*(2*weight X s k)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ l

#print axioms growth
#print axioms separate
end DefectGrowth263
