import Mathlib

namespace Loro

/-- A column segment beginning at row r, with the given turn decisions. -/
def Segment (turn : ℕ → Prop) (x : ℕ → ℤ) (r L : ℕ) : Prop :=
  ∀ i < L, (turn i → x (i+1) = 4*((r:ℤ)+i)+1-2*x i) ∧
            (¬turn i → x (i+1) = 2*x i)

/-- The affine defect of three aligned trajectories doubles in absolute
value at each step. No periodicity within the common block is needed. -/
theorem defect (turn : ℕ → Prop) (x y z : ℕ → ℤ) (r b L : ℕ)
    (hx : Segment turn x r L) (hy : Segment turn y (b*r) L)
    (hz : Segment turn z (b*(b*r)) L) :
    ∀ i ≤ L, |z i - y i - b * (y i - x i)| =
      2^i * |z 0 - y 0 - b * (y 0 - x 0)| := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i < L := hi
    rw [pow_succ', mul_assoc, ← ih (by omega)]
    by_cases t : turn i
    · have eq : z (i+1) - y (i+1) - b * (y (i+1) - x (i+1)) =
          -2 * (z i - y i - b * (y i - x i)) := by
        rw [(hx i h).1 t, (hy i h).1 t, (hz i h).1 t]
        push_cast
        ring
      rw [eq, abs_mul]
      norm_num
    · have eq : z (i+1) - y (i+1) - b * (y (i+1) - x (i+1)) =
          2 * (z i - y i - b * (y i - x i)) := by
        rw [(hx i h).2 t, (hy i h).2 t, (hz i h).2 t]
        ring
      rw [eq, abs_mul]
      norm_num

theorem scaling (turn : ℕ → Prop) (x y z : ℕ → ℤ) (r b L M : ℕ)
    (hx : Segment turn x r L) (hy : Segment turn y (b*r) L)
    (hz : Segment turn z (b*(b*r)) L)
    (sx : 0 ≤ x L ∧ x L ≤ M) (sy : 0 ≤ y L ∧ y L ≤ M)
    (sz : 0 ≤ z L ∧ z L ≤ M) (large : (b+1)*M < 2^L) :
    z 0 - y 0 = b * (y 0 - x 0) := by
  have bound : |z L - y L - b * (y L - x L)| ≤ ((b:ℤ)+1)*M := by
    have low := mul_le_mul_of_nonneg_left (show -(M:ℤ) ≤ y L - x L by omega)
      (Int.natCast_nonneg b)
    have high := mul_le_mul_of_nonneg_left (show y L - x L ≤ (M:ℤ) by omega)
      (Int.natCast_nonneg b)
    rw [mul_neg] at low
    rw [add_mul, one_mul, abs_le]
    omega
  rw [defect turn x y z r b L hx hy hz L le_rfl] at bound
  by_contra h
  have big : ((b:ℤ)+1)*M < (2:ℤ)^L := by exact_mod_cast large
  have pos : 1 ≤ |z 0 - y 0 - b * (y 0 - x 0)| := by
    have := abs_pos.mpr (sub_ne_zero.mpr h)
    omega
  exact big.not_ge ((le_mul_of_one_le_right (by positivity) pos).trans bound)

/-- A bounded integer slope trajectory can encode only an eventually
periodic limiting turn word. At the midpoint either decision leads to
the upper endpoint, then to zero, which forces doubling forever. -/
theorem slope_period (D : ℕ) (hd : 0 < D) (turn : ℕ → Prop) (z : ℕ → ℤ)
    (bounds : ∀ i, 0 ≤ z i ∧ z i ≤ 2*D)
    (step : ∀ i, (turn i → z (i+1) = 4*D - 2*z i) ∧
                 (¬turn i → z (i+1) = 2*z i)) :
    ∃ a p : ℕ, 0 < p ∧ ∀ t : ℕ, turn (a+t+p) ↔ turn (a+t) := by
  by_cases zero : ∃ i, z i = 0
  · obtain ⟨i,hi⟩ := zero
    have stays (t : ℕ) : z (i+t) = 0 ∧ ¬turn (i+t) := by
      induction t with
      | zero =>
        refine ⟨hi,fun h => ?_⟩
        have := (step i).1 h
        have := bounds (i+1)
        omega
      | succ t ih =>
        have e := (step (i+t)).2 ih.2
        rw [ih.1,mul_zero] at e
        refine ⟨e,fun h => ?_⟩
        have := (step (i+t+1)).1 h
        have := bounds (i+t+1+1)
        omega
    exact ⟨i,1,by decide,fun t => iff_of_false (stays (t+1)).2 (stays t).2⟩
  push Not at zero
  have interior (i : ℕ) : z i < 2*D := by
    have := bounds i
    have := bounds (i+1)
    have := zero (i+1)
    by_cases h : turn i
    · have := (step i).1 h; omega
    have := (step i).2 h; omega
  have sync (i j : ℕ) (e : z i = z j) : (turn i ↔ turn j) ∧ z (i+1) = z (j+1) := by
    have := interior (i+1)
    have := interior (j+1)
    have u := step i
    have v := step j
    by_cases s : turn i <;> by_cases t : turn j <;> simp [s,t] at u v ⊢ <;> omega
  let f : Fin (2*D+1) → Fin (2*D) := fun i =>
    ⟨(z i.val).toNat,by have := interior i.val; omega⟩
  have coll : ¬ Function.Injective f := by
    intro inj
    have := Fintype.card_le_of_injective f inj
    simp at this
  unfold Function.Injective at coll
  push Not at coll
  obtain ⟨i,j,eq,ne⟩ := coll
  have eq' := congrArg Fin.val eq
  change (z i.val).toNat = (z j.val).toNat at eq'
  have := bounds i.val
  have := bounds j.val
  have pair : ∃ a p : ℕ, 0 < p ∧ z (a+p) = z a := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i.val,j.val-i.val,by omega,by rw [Nat.add_sub_of_le h.le]; omega⟩
    exact ⟨j.val,i.val-j.val,by omega,by rw [Nat.add_sub_of_le h.le]; omega⟩
  obtain ⟨a,p,hp,e⟩ := pair
  refine ⟨a,p,hp,fun t => (sync _ _ ?_).1⟩
  induction t with
  | zero => exact e
  | succ t ih =>
    rw [show a+t.succ+p = a+t+p+1 by omega]
    exact (sync _ _ ih).2

#print axioms scaling
#print axioms slope_period
end Loro
