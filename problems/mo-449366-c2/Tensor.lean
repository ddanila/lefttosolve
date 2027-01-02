import Fixed
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Two nonparallel rank-one tensors. The principal part of the second
tensor contributes at most quadratically in its transverse frequency.
All terms containing two or more transverse factors get absorbed by
the loss in the first tensor, away from its zero set.
-/

def L (B : ℝ) : E →L[ℝ] ℝ := X + B • Y
theorem L_apply (B : ℝ) (v : E) : L B v = X v + B*Y v := rfl
def cap (B : ℝ) (m : ℕ) := (1+B)^m
def cost (B : ℝ) (m : ℕ) := m*B

variable {m : ℕ} {B a b : ℝ}

theorem xy_bounds (v : E) (hv : ‖v‖ ≤ 1) :
    |X v| ≤ 1 ∧ |Y v| ≤ 1 ∧ (X v)^2+(Y v)^2 ≤ 1 := by
  have h := pow_le_pow_left₀ (norm_nonneg v) hv 2
  rw [sq_coords,one_pow] at h
  refine ⟨?_,?_,h⟩
  · exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith only [h,sq_nonneg (Y v)]) zero_le_one
  · exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith only [h,sq_nonneg (X v)]) zero_le_one

theorem cap_pos (hb : 0 ≤ B) (m : ℕ) : 1 ≤ cap B m :=
  one_le_pow₀ (by linarith)

theorem cost_nonneg (hb : 0 ≤ B) (m : ℕ) : 0 ≤ cost B m := by unfold cost; positivity

theorem linear_cap (hb : 0 ≤ B) (m : ℕ) : cost B m ≤ cap B m := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ B by linarith) m
  unfold cost cap
  linarith only [h]

theorem product_unit (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |∏ i, X (v i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => (xy_bounds _ (hv i)).1)

theorem remainder (hb : 0 ≤ B) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1)
    (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hy : ∀ i, |Y (v i)| ≤ q) :
    |(∏ i, L B (v i)) - ∏ i, X (v i)| ≤ cost B m*q + cap B m*q^2 := by
  induction m with
  | zero =>
    simp [cost,cap,sq_nonneg]
  | succ m ih =>
    let U := ∏ i : Fin m, L B (v i.succ)
    let V := ∏ i : Fin m, X (v i.succ)
    have hV : |V| ≤ 1 := product_unit (fun i : Fin m => v i.succ) (fun i => hv i.succ)
    have hR : |U-V| ≤ cost B m*q + cap B m*q^2 :=
      ih (fun i => v i.succ) (fun i => hv i.succ) (fun i => hy i.succ)
    have hX := (xy_bounds (v 0) (hv 0)).1
    have hc := cost_nonneg hb m
    have hC := cap_pos hb m
    have hbq : |B*Y (v 0)| ≤ B*q := by
      rw [abs_mul,abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left (hy 0) hb
    have hL : |L B (v 0)| ≤ 1+B*q := by
      rw [L_apply]
      exact (abs_add_le _ _).trans (add_le_add hX hbq)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    change |L B (v 0)*U - X (v 0)*V| ≤ _
    rw [show L B (v 0)*U - X (v 0)*V = X (v 0)*(U-V) + (B*Y (v 0))*U by
      rw [L_apply]; ring]
    have hU : |U| ≤ 1 + (cap B m - 1)*q := by
      clear hL hR ih
      unfold U
      rw [Finset.abs_prod]
      have h := Finset.prod_le_prod (s := Finset.univ)
        (f := fun i : Fin m => |L B (v i.succ)|) (g := fun _ => 1+B*q)
        (fun i _ => abs_nonneg _) (by
          intro i _
          rw [L_apply]
          refine (abs_add_le _ _).trans (add_le_add (xy_bounds _ (hv _)).1 ?_)
          rw [abs_mul,abs_of_nonneg hb]
          exact mul_le_mul_of_nonneg_left (hy _) hb)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      refine h.trans ?_
      clear h U V hV hX hbq hv hy v
      induction m with
      | zero => simp [cap]
      | succ m ih =>
        have hz := ih (cost_nonneg hb m) (cap_pos hb m)
        have H := mul_le_mul_of_nonneg_right hz (show 0 ≤ 1+B*q by positivity)
        unfold cap at *
        rw [pow_succ (1+B*q),pow_succ (1+B)]
        have e := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr (cap_pos hb m)))
          (mul_nonneg hq (sub_nonneg.mpr h1))
        unfold cap at e
        linarith only [e,H]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hX hR (abs_nonneg _) zero_le_one)
      (mul_le_mul hbq hU (abs_nonneg _) (by positivity))).trans ?_
    unfold cost cap
    rw [Nat.cast_succ,pow_succ (1+B)]
    linarith only [mul_nonneg hb (sq_nonneg q)]

end Tilt
