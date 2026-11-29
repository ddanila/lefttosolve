import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Moments

/-! Interpret the continued-fraction truncations by a finite-height resolvent. -/

namespace A125054

open PowerSeries

abbrev Series := PowerSeries ℚ

noncomputable def denominator : Nat → Nat → Series
  | 0, _ => 1
  | d+1, j => 1 - C (fractionWeight j : ℚ) * X * (denominator d (j+1))⁻¹

theorem denominator_const (d j : Nat) : constantCoeff (denominator d j) = 1 := by
  cases d <;> simp [denominator, map_sub, map_mul, constantCoeff_X]

theorem denominator_cancel (d j : Nat) :
    denominator d j * (denominator d j)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [denominator_const])

noncomputable def heightTail (d h : Nat) : Series := denominator (d-h) h

theorem heightTail_step {d h : Nat} (below : h < d) :
    heightTail d h =
      1 - C (fractionWeight h : ℚ) * X * (heightTail d (h+1))⁻¹ := by
  unfold heightTail
  rw [show d-h = (d-(h+1))+1 by omega]
  rfl

theorem heightTail_end (d : Nat) : heightTail d d = 1 := by
  simp [heightTail, denominator]

/-- Return series from height h, counting excess pairs above the net descent. -/
noncomputable def returnSeries (d : Nat) : Nat → Series
  | 0 => (heightTail d 0)⁻¹
  | h+1 =>
    if h < d then
      C (fractionWeight h : ℚ) * (heightTail d (h+1))⁻¹ * returnSeries d h
    else 0

theorem return_mul_tail {d h : Nat} (below : h < d) :
    heightTail d (h+1) * returnSeries d (h+1) =
      C (fractionWeight h : ℚ) * returnSeries d h := by
  rw [returnSeries, if_pos below]
  calc
    _ = (heightTail d (h+1) * (heightTail d (h+1))⁻¹) *
          (C (fractionWeight h : ℚ) * returnSeries d h) := by ring
    _ = _ := by rw [heightTail, denominator_cancel, one_mul]

theorem return_zero_equation (d : Nat) :
    returnSeries d 0 = 1 + X * returnSeries d 1 := by
  cases d with
  | zero => simp [returnSeries, heightTail, denominator]
  | succ d =>
    have below : 0 < d+1 := by omega
    have e : heightTail (d+1) 0 * returnSeries (d+1) 0 = 1 := by
      rw [returnSeries, heightTail, denominator_cancel]
    rw [heightTail_step below, sub_mul, one_mul] at e
    rw [sub_eq_iff_eq_add] at e
    rw [e]
    conv_rhs => rw [returnSeries, if_pos below]
    ring

theorem return_succ_equation {d h : Nat} (below : h < d) :
    returnSeries d (h+1) =
      C (fractionWeight h : ℚ) * returnSeries d h + X * returnSeries d (h+2) := by
  have e := return_mul_tail below
  by_cases inner : h+1 < d
  · rw [heightTail_step inner, sub_mul, one_mul, sub_eq_iff_eq_add] at e
    rw [e]
    conv_rhs => rw [returnSeries, if_pos inner]
    ring
  · have last : h+1 = d := by omega
    rw [last, heightTail_end, one_mul] at e
    have endZero : returnSeries d (d+1) = 0 := by simp [returnSeries]
    rw [show h+2 = d+1 by omega, endZero, mul_zero, add_zero, last, e]

theorem short_walk_zero (length h : Nat) (short : length < h) :
    iterate dyckStep length origin h = 0 := by
  induction length generalizing h with
  | zero => simp [iterate, origin, show h ≠ 0 by omega]
  | succ length ih =>
    cases h with
    | zero => omega
    | succ h =>
      simp only [iterate, dyckStep, ih h (by omega), ih (h+2) (by omega),
        mul_zero, add_zero]

theorem coeff_returnSeries_aux (d length : Nat) :
    ∀ n h, length = 2*n+h → n+h ≤ d →
      coeff n (returnSeries d h) = (iterate dyckStep length origin h : ℚ) := by
  induction length using Nat.strong_induction_on with
  | h length ih =>
    intro n h eq bounded
    cases h with
    | zero =>
      rw [return_zero_equation, map_add]
      cases n with
      | zero =>
        subst length
        simp [coeff_zero_X_mul, iterate, origin]
      | succ n =>
        have prev := ih (2*n+1) (by omega) n 1 rfl (by omega)
        rw [coeff_one, coeff_succ_X_mul, prev,
          show length = (2*n+1)+1 by omega]
        simp [iterate, dyckStep]
    | succ h =>
      rw [return_succ_equation (by omega : h < d), map_add, coeff_C_mul]
      cases n with
      | zero =>
        have prev := ih h (by omega) 0 h (by omega) (by omega)
        rw [coeff_zero_X_mul, prev, show length = h+1 by omega]
        simp [iterate, dyckStep, short_walk_zero h (h+2) (by omega)]
      | succ n =>
        have left := ih (2*(n+1)+h) (by omega) (n+1) h rfl (by omega)
        have right := ih (2*(n+1)+h) (by omega) n (h+2) (by omega) (by omega)
        rw [coeff_succ_X_mul, left, right, show length = (2*(n+1)+h)+1 by omega]
        simp [iterate, dyckStep]

theorem coeff_returnSeries (d n h : Nat) (bounded : n+h ≤ d) :
    coeff n (returnSeries d h) = (iterate dyckStep (2*n+h) origin h : ℚ) :=
  coeff_returnSeries_aux d (2*n+h) n h rfl bounded

theorem coeff_truncation (d n : Nat) (bounded : n ≤ d) :
    coeff n ((denominator d 0)⁻¹) = (moment dyckStep (2*n) : ℚ) := by
  simpa [returnSeries, heightTail, moment] using coeff_returnSeries d n 0 (by omega)

noncomputable def conjecturedSeries (d : Nat) : Series :=
  (1 - X)⁻¹ * (1 + C (2 : ℚ) * X * (denominator d 0)⁻¹)

theorem conjecturedSeries_equation (d : Nat) :
    conjecturedSeries d =
      1 + X * conjecturedSeries d + X * (C (2 : ℚ) * (denominator d 0)⁻¹) := by
  have cancel : (1 - X : Series) * (1 - X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [map_sub, constantCoeff_X])
  have e : (1-X) * conjecturedSeries d = 1 + C (2 : ℚ) * X * (denominator d 0)⁻¹ := by
    rw [conjecturedSeries, ← mul_assoc, cancel, one_mul]
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at e
  calc
    _ = _ := e
    _ = _ := by ring

theorem coeff_conjecturedSeries (d n : Nat) (bounded : n ≤ d+1) :
    coeff n (conjecturedSeries d) = (moment original n : ℚ) := by
  induction n with
  | zero =>
    rw [conjecturedSeries_equation, map_add, map_add]
    simp [coeff_zero_X_mul]
    rfl
  | succ n ih =>
    rw [conjecturedSeries_equation, map_add, map_add, coeff_one,
      coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul,
      ih (by omega), coeff_truncation d n (by omega), contracted_moments,
      first_difference]
    simp

theorem eventually_coeff_conjecturedSeries (n : Nat) :
    ∃ N : Nat, ∀ d ≥ N, coeff n (conjecturedSeries d) = (moment original n : ℚ) := by
  refine ⟨n-1, fun d bound => coeff_conjecturedSeries d n ?_⟩
  omega

#print axioms coeff_truncation
#print axioms eventually_coeff_conjecturedSeries

end A125054
