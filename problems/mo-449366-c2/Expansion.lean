import Tensor
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

variable {m : ℕ} {B a b : ℝ}

abbrev Form (m : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ

def Pattern (B a b : ℝ) (T : Form m) : Prop :=
  ∀ v, T v = a * (∏ i, X (v i)) + b * ∏ i, L B (v i)

variable {T : Form m}

theorem cost_bound (hm : 0 < m) (hB : 0 ≤ B)
    (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ |∏ i, X (v i)| ≤ 1 - r^2/2 ∧
      |(∏ i, L B (v i)) - ∏ i, X (v i)| ≤ cost B m*r + cap B m*r^2 := by
  obtain ⟨i,hi,hi'⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun j => |Y (v j)|) ⟨⟨0,hm⟩, Finset.mem_univ _⟩
  have hx := xy_bounds _ (hv i)
  refine ⟨_,abs_nonneg _,hx.2.1,?_,remainder hB (abs_nonneg _) hx.2.1 _ hv
    (fun j => hi' j (Finset.mem_univ j))⟩
  rw [Finset.abs_prod,← Finset.prod_erase_mul _ _ hi,sq_abs]
  have h : ∏ j ∈ (Finset.univ.erase i), |X (v j)| ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => (xy_bounds _ (hv j)).1)
  apply (mul_le_of_le_one_left (abs_nonneg _) h).trans
  have H := sq_nonneg (1-|X (v i)|)
  nlinarith only [H,hx.2.2,sq_abs (X (v i))]

theorem norm_sq_bound {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ v : Fin m → E, (∀ i, ‖v i‖ ≤ 1) → |T v| ^ 2 ≤ s) : ‖T‖ ^ 2 ≤ s := by
  suffices hh : ‖T‖ ≤ √s from (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hs)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let w := fun i => ‖v i‖⁻¹ • v i
  have hw (i) : ‖w i‖ ≤ 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rcases eq_or_ne (v i) 0 with hz|hz
    · simp [hz]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he : v = fun i => ‖v i‖ • w i := by
    funext i
    unfold w
    rcases eq_or_ne (v i) 0 with hz|hz
    · simp [hz]
    · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
  have hu : ‖T w‖ ≤ √s := by
    rw [Real.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg _) hs).mpr (h w hw)
  have he' := congrArg T he
  rw [ContinuousMultilinearMap.map_smul_univ] at he'
  rw [he',norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

theorem base_lower (h : Pattern B a b T) : (a+b)^2 ≤ ‖T‖^2 := by
  have H := T.le_opNorm (fun _ => xy 1 0)
  have hz : ‖xy 1 0‖ = 1 := by
    have u := sq_coords (xy 1 0)
    change _ = (1:ℝ)^2 + (0:ℝ)^2 at u
    nlinarith [norm_nonneg (xy 1 0)]
  have hx : X (xy 1 0) = 1 := rfl
  have hy : L B (xy 1 0) = 1 := by rw [L_apply,hx,show Y (xy 1 0) = 0 from rfl]; ring
  rw [h] at H
  simp only [hx,hy,hz,Finset.prod_const_one,mul_one,Real.norm_eq_abs] at H
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) H 2

/-- Bounding the norm globally and away from zeros. The second bound
is independent of the large powers of the transverse component. -/
theorem tensor_bound (hm : 0 < m) (hB : 0 ≤ B) (h : Pattern B a b T)
    {c : ℝ} (hc : 0 ≤ c) (hC : cost B m ≤ c)
    (hcase : (8*cap B m*|b| ≤ |a+b|) ∨ (2 * cap B m ≤ c)) :
    ‖T‖^2 ≤ (a+b)^2 + 9*c^2*b^2 := by
  let A := |a+b|
  let R := c * |b|
  have hA : 0 ≤ A := abs_nonneg _
  have hR : 0 ≤ R := mul_nonneg hc (abs_nonneg _)
  have hR2 : c^2*b^2 = R^2 := by rw [show R = c*|b| by rfl,mul_pow,sq_abs]
  by_cases hz : 8*cap B m*|b| ≤ |a+b|
  · have hu : cap B m*|b| ≤ A/8 := by unfold A; linarith only [hz]
    have hR' : cost B m*|b| ≤ A/8 :=
      (mul_le_mul_of_nonneg_right (linear_cap hB m) (abs_nonneg _)).trans hu
    apply norm_sq_bound (by positivity)
    intro v hv
    obtain ⟨r,hr,h1,hx,hy⟩ := cost_bound hm hB v hv
    let r0 := cost B m*|b|
    have hlo : 0 ≤ r0 := mul_nonneg (cost_nonneg hB m) (abs_nonneg _)
    have hhi : r0 ≤ R := mul_le_mul_of_nonneg_right hC (abs_nonneg _)
    have hv' : |T v| ≤ A + r0*r - A*r^2/4 := by
      rw [h,show a*(∏ i, X (v i)) + b*(∏ i, L B (v i)) =
          (a+b)*(∏ i, X (v i))+b*((∏ i, L B (v i)) - ∏ i, X (v i)) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      have h2 := mul_le_mul_of_nonneg_left hx hA
      have h3 := mul_le_mul_of_nonneg_left hy (abs_nonneg b)
      have h4 := mul_le_mul_of_nonneg_right hu (sq_nonneg r)
      have h5 := mul_nonneg hA (sq_nonneg r)
      unfold r0
      change A * _ + _ ≤ _
      linarith only [h2,h3,h4,h5]
    have hv1 : |T v| ≤ 2*A := by
      have hv2 := mul_le_of_le_one_right hlo h1
      change r0 ≤ A/8 at hR'
      linarith only [hv',hv2,hR',hA,mul_nonneg hA (sq_nonneg r)]
    have test : A * (|T v| - A) ≤ R^2 := by
      apply le_trans _ (pow_le_pow_left₀ hlo hhi 2)
      linarith only [mul_le_mul_of_nonneg_left hv' hA,sq_nonneg (r0 - A*r/2)]
    rw [mul_assoc 9,hR2,← sq_abs (a+b)]
    change _ ≤ A^2 + _
    rcases le_total |T v| A with ha|ha
    · linarith only [pow_le_pow_left₀ (abs_nonneg _) ha 2,sq_nonneg R]
    · linarith only [test,mul_le_mul_of_nonneg_right hv1 (sub_nonneg.mpr ha),sq_nonneg R]
  · have hh : A ≤ 8*cap B m*|b| := le_of_not_ge hz
    have hcase := hcase.resolve_left hz
    have huge : A ≤ 4*R := by
      unfold R
      linarith only [hh,mul_le_mul_of_nonneg_right hcase (abs_nonneg b)]
    apply norm_sq_bound (by positivity)
    intro v hv
    obtain ⟨r,hr,h1,hx,hy⟩ := cost_bound hm hB v hv
    have hx' := product_unit v hv
    have hy' : |(∏ i, L B (v i)) - ∏ i, X (v i)| ≤ c := by
      have hu := mul_le_of_le_one_right (cost_nonneg hB m) h1
      have ht := mul_le_of_le_one_right (zero_le_one.trans (cap_pos hB m))
        (show r^2 ≤ 1 by nlinarith)
      linarith only [hy,hcase,hu,ht,linear_cap hB m]
    have hx2 : |T v| ≤ A + R := by
      rw [h,show a*(∏ i, X (v i)) + b*(∏ i, L B (v i)) =
          (a+b)*(∏ i, X (v i))+b*((∏ i, L B (v i)) - ∏ i, X (v i)) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_right hA hx')
        ((mul_le_mul_of_nonneg_left hy' (abs_nonneg b)).trans_eq (mul_comm _ _))
    rw [mul_assoc 9,hR2,← sq_abs (a+b)]
    change _ ≤ A^2 + _
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hx2 2,mul_le_mul_of_nonneg_right huge hR]

end Tilt
