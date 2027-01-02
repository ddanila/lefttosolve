import Expansion
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

variable {m : ℕ} {B a b : ℝ} {T : Form m}

/-- Vary one vector, fix all others along X. -/
theorem tensor_lower (hm : 0 < m) (h : Pattern B a b T) :
    (a+b)^2 + (B*b)^2 ≤ ‖T‖^2 := by
  rcases m with _|k
  · omega
  let w := xy (a+b) (B*b)
  let e := xy 1 0
  let v : Fin (k+1) → E := Fin.cons w (fun _ => e)
  have he : ‖e‖ = 1 := by
    have u := sq_coords e
    change _ = (1:ℝ)^2 + (0:ℝ)^2 at u
    nlinarith [norm_nonneg e]
  have hw : ‖w‖ ^ 2 = (a+b)^2 + (B*b)^2 := sq_coords w
  have H := T.le_opNorm v
  rw [h, Real.norm_eq_abs, Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => L B (v i)),
    Fin.prod_univ_succ (fun i => ‖v i‖)] at H
  have hx : X e = 1 := rfl
  have hy : L B e = 1 := by rw [L_apply,hx,show Y e = 0 from rfl]; ring
  simp only [v,Fin.cons_zero,Fin.cons_succ,hx,hy,he,Finset.prod_const_one,mul_one] at H
  have eq : a * X w + b * L B w = ‖w‖ ^ 2 := by
    rw [L_apply,hw]
    change a*(a+b)+b*((a+b)+B*(B*b)) = _
    ring
  rw [eq,abs_of_nonneg (sq_nonneg _),sq] at H
  rw [← hw]
  rcases (norm_nonneg w).eq_or_lt with he|he
  · rw [← he]; simp
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_right H he) 2

def big (B : ℝ) (m : ℕ) := 9 * (2 * cap B m)^2

/-- Only use the rough estimate inside a shrinking neighborhood of
the zeros of the principal cosine. -/
theorem combined (hm : 0 < m) (hB : 0 ≤ B) (h : Pattern B a b T)
    {t : ℝ} (hb : |b| ≤ t) :
    ‖T‖ ^ 2 ≤ ((a+b)^2 + 9 * (cost B m)^2 * b^2) +
      (if |a| ≤ (8*cap B m + 1)*t then big B m * t^2 else 0) := by
  have hc := cap_pos hB m
  have hC := cost_nonneg hB m
  split_ifs with he
  · have hh := tensor_bound hm hB h (by linarith : 0 ≤ 2*cap B m)
      (by linarith only [hc,linear_cap hB m]) (Or.inr le_rfl)
    have h2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
    rw [sq_abs] at h2
    unfold big
    linarith only [hh,mul_le_mul_of_nonneg_left h2 (sq_nonneg (2*cap B m)),
      mul_nonneg (sq_nonneg (cost B m)) (sq_nonneg b)]
  · rw [add_zero]
    apply tensor_bound hm hB h hC le_rfl
    left
    have hu := abs_sub (a+b) b
    rw [add_sub_cancel_right] at hu
    linarith only [he,hu,hb,mul_le_mul_of_nonneg_left hb (show 0 ≤ cap B m by linarith)]

end Tilt
