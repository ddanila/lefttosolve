import OMAStatements.S_oeis_a282226

namespace FourSquares
open OMA.S_oeis_a282226

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def reps (m : ℕ) : Set Quad :=
  {t | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = m ∧
    t.2.2.1 ≤ t.2.2.2 ∧ IsSquare t.1 ∧ IsSquare (t.1 + 24 * t.2.1)}

lemma finite (m : ℕ) : (reps m).Finite := by
  apply (Set.finite_Iic (m,m,m,m)).subset
  rintro ⟨x,y,z,w⟩ ⟨h,_,_,_⟩
  change x^2 + y^2 + z^2 + w^2 = m at h
  change x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ w ≤ m
  have aux (a : ℕ) : a ≤ a^2 := Nat.le_self_pow (by decide) _
  have := aux x
  have := aux y
  have := aux z
  have := aux w
  omega

def scale (d : ℕ) (u : Quad) : Quad :=
  (d^2*u.1,d^2*u.2.1,d^2*u.2.2.1,d^2*u.2.2.2)

lemma preserve (n d : ℕ) : scale d '' reps (n^2) ⊆ reps ((d^2*n)^2) := by
  rintro _ ⟨⟨x,y,z,w⟩,⟨h,l,⟨a,ha⟩,⟨b,hb⟩⟩,rfl⟩
  simp only [scale, reps, Set.mem_ofPred] at *
  refine ⟨?_, Nat.mul_le_mul_left _ l, ⟨d*a,?_⟩, ⟨d*b,?_⟩⟩
  · rw [mul_pow (d^2) n, ← h]; ring
  · rw [ha]; ring
  · calc
      _ = d^2 * (x+24*y) := by ring
      _ = _ := by rw [hb]; ring

/-- Scaling by a square preserves all representations. A fresh Pythagorean
pair has first leg strictly between zero and the scale, so is new. -/
theorem grow (n : ℕ) (hn : 0 < n) : ∃ m : ℕ, n < m ∧ r (n^2) < r (m^2) := by
  let s := 2*n
  let d := (s+1)^2+1
  let z := 2*(s+1)*n*d
  let w := (s^2+2*s)*n*d
  have hd : 1 < d := Nat.succ_lt_succ (by positivity : 0 < (s+1)^2)
  have hz : 0 < z := by unfold z s d; positivity
  have small : z < d^2 := by
    have h : 2*(s+1)*n < d := by unfold d s; nlinarith
    exact (Nat.mul_lt_mul_of_pos_right h (by omega : 0 < d)).trans_eq (sq d).symm
  have zw : z ≤ w := by
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul_right n (by unfold s; nlinarith))
  have extra : (0,0,z,w) ∈ reps ((d^2*n)^2) := by
    refine ⟨?_,zw,⟨0,rfl⟩,⟨0,rfl⟩⟩
    change 0^2+0^2+z^2+w^2=(d^2*n)^2
    unfold z w d
    ring
  have inj : Function.Injective (scale d) := by
    rintro ⟨a,b,c,e⟩ ⟨i,j,k,l⟩ h
    have h0 : d^2 ≠ 0 := by positivity
    simpa only [scale, Prod.mk.injEq, mul_right_inj' h0] using h
  refine ⟨d^2*n, by nlinarith [Nat.mul_lt_mul_of_pos_right hd hn], ?_⟩
  change (reps (n^2)).ncard < (reps ((d^2*n)^2)).ncard
  rw [← Set.ncard_image_of_injective _ inj]
  apply Set.ncard_lt_ncard _ (finite _)
  refine ⟨preserve n d, fun h => ?_⟩
  obtain ⟨v,_,eq⟩ := h extra
  have hv : d^2 * v.2.2.1 = z := congrArg (fun u : Quad => u.2.2.1) eq
  exact (not_le.mpr small) (Nat.le_of_dvd hz ⟨_,hv.symm⟩)

theorem unbounded (k : ℕ) : ∃ n : ℕ, 0 < n ∧ k ≤ r (n^2) := by
  induction k with
  | zero => exact ⟨1,by decide,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,hn,h⟩ := ih
    obtain ⟨m,hm,lt⟩ := grow n hn
    exact ⟨m,hn.trans hm, Nat.succ_le_of_lt (h.trans_lt lt)⟩

end FourSquares
#print axioms FourSquares.unbounded
