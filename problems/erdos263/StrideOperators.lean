import MovingRigidity

/-! Local transfer, propagation, and coprime descent for integer differences. -/
namespace StrideOperators263
open AdaptiveWeighted263 OriginScale263

theorem restrictDiff (g : ℕ → ℤ) (i s r j : ℕ) :
    diff (fun k => g (i+s*k)) 1 r j = diff g s r (i+s*j) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => rw [diff,diff,span,span,ih,ih]; simp [Nat.mul_add,add_assoc]

theorem commuteOne (g : ℕ → ℤ) (a b r : ℕ) :
    diff (span g a) b r = span (diff g b r) a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [diff,ih,diff]
    funext j
    simp only [span,add_assoc,show b+a = a+b from Nat.add_comm _ _]
    ring

theorem exchange (g : ℕ → ℤ) (a b r t : ℕ) :
    diff (diff g a r) b t = diff (diff g b t) a r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [diff,commuteOne,ih,diff]

theorem nextOrder (g : ℕ → ℤ) (s r : ℕ) : diff (span g s) s r = diff g s (r+1) := by
  rw [commuteOne,diff]

/-- Passing to stride six costs exactly (6-s) extra positions per order. -/
theorem six (g : ℕ → ℤ) (s : ℕ) (hs : s=2 ∨ s=3) (r i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+(6-s)*r → diff g s r j = 0) :
    diff g 6 r i = 0 := by
  induction r generalizing g with
  | zero => exact h i le_rfl (by omega)
  | succ r ih =>
    rw [← nextOrder]
    apply ih
    intro j lo hi
    rw [commuteOne,span]
    simp only [diff,span] at h
    rcases hs with rfl|rfl
    · have a := h j lo (by omega)
      have b := h (j+2) (by omega) (by omega)
      have c := h (j+4) (by omega) (by omega)
      exact sub_eq_zero.mpr ((sub_eq_zero.mp c).trans ((sub_eq_zero.mp b).trans (sub_eq_zero.mp a)))
    · have a := h j lo (by omega)
      have b := h (j+3) (by omega) (by omega)
      exact sub_eq_zero.mpr ((sub_eq_zero.mp b).trans (sub_eq_zero.mp a))

theorem raiseOrder (g : ℕ → ℤ) (r d j : ℕ)
    (h : ∀ t, j ≤ t → t ≤ j+6*d → diff g 6 r t = 0) :
    diff g 6 (r+d) j = 0 := by
  induction d generalizing j with
  | zero => exact h j le_rfl (by omega)
  | succ d ih =>
    rw [← Nat.add_assoc,diff,span,ih _ (fun t l u => h t (by omega) (by omega)),
        ih j (fun t l u => h t l (by omega)),sub_zero]

#print axioms raiseOrder

theorem overlap (g : ℕ → ℤ) (N : ℕ)
    (h : ∀ n ≥ N, ∀ j, 22*n ≤ j → j ≤ 22*n+35 → diff g 6 (2*n) j = 0)
    (j n : ℕ) (hn : N ≤ n) (hj : 22*n ≤ j) : diff g 6 (2*n) j = 0 := by
  induction j using Nat.strong_induction_on generalizing n with
  | h j ih =>
    by_cases sm : j ≤ 22*n+35
    · exact h n hn j hj sm
    have t := ih (j-12) (by omega) (n+1) (by omega) (by omega)
    rw [Nat.mul_succ 2,diff,span,diff,span,span,show j-12+6+6=j by omega,
      ih (j-12+6) (by omega) n hn (by omega),ih (j-12) (by omega) n hn (by omega)] at t
    omega

theorem afterZero (g : ℕ → ℤ) (s r m : ℕ) (h : ∀ j ≥ m, g j = 0) :
    ∀ j ≥ m, diff g s r j = 0 := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro j hj
    rw [diff,span,ih _ (by omega),ih _ hj,sub_zero]

theorem propagate (g : ℕ → ℤ) (m r : ℕ) (h : ∀ j ≥ m, diff g 6 r j = 0)
    (block : ∀ j, m ≤ j → j < m+6*r → g j = 0) : ∀ j ≥ m, g j = 0 := by
  induction r generalizing g with
  | zero => exact h
  | succ r ih =>
    have step := ih (span g 6) (by rw [nextOrder]; exact h) (by
      intro j lo hi
      rw [span,block _ (by omega) (by omega),block j lo (by omega),sub_zero])
    intro j hj
    induction j using Nat.strong_induction_on with
    | h j rec =>
      by_cases l : j < m+6
      · exact block j hj (by omega)
      have t := step (j-6) (by omega)
      rw [span,show j-6+6=j by omega,rec (j-6) (by omega) (by omega),sub_zero] at t
      exact t

/-- D₁ = D₃ - E D₂. Repeated descent avoids dividing coefficients. -/
theorem combine (g : ℕ → ℤ) (a b m : ℕ)
    (u : ∀ j ≥ m, diff g 2 a j = 0) (v : ∀ j ≥ m, diff g 3 b j = 0) :
    ∀ j ≥ m, diff g 1 (a+b) j = 0 := by
  induction a generalizing g b with
  | zero => exact afterZero _ _ _ _ u
  | succ a ia =>
    induction b generalizing g with
    | zero => exact afterZero _ _ _ _ v
    | succ b ib =>
      have x := ia (span g 2) (b+1) (by rw [nextOrder]; exact u) (by
        rw [commuteOne]
        intro j hj
        rw [span,v _ (by omega),v _ hj,sub_zero])
      have y := ib (span g 3) (by
        rw [commuteOne]
        intro j hj
        rw [span,u _ (by omega),u _ hj,sub_zero]) (by rw [nextOrder]; exact v)
      rw [commuteOne] at x y
      intro j hj
      have l := x (j+1) (by omega)
      have r := y j hj
      rw [show a+1+b=a+(b+1) by omega,span] at r
      rw [span,show j+1+2=j+3 by omega] at l
      rw [show a+1+(b+1)=a+(b+1)+1 by omega,diff,span]
      omega

#print axioms restrictDiff
#print axioms commuteOne
#print axioms exchange
#print axioms nextOrder
#print axioms six
#print axioms overlap
#print axioms afterZero
#print axioms propagate
#print axioms combine
end StrideOperators263
