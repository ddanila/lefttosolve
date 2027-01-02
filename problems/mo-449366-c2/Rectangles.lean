import Edges
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

variable {u : E → ℝ} {M : E →L[ℝ] ℝ} {v : E} {r : ℝ → ℝ → E}
variable {a b c d : ℝ}

theorem int_cont {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (hab : a ≤ b) :
    Continuous (fun x => ∫ y in a..b, g x y) := by
  simp only [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous hg isCompact_Icc

theorem swap {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g))
    (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, g x y) = ∫ y in c..d, ∫ x in a..b, g x y := by
  simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  have hi : IntegrableOn (Function.uncurry g) (Icc (a,c) (b,d))
      ((volume : Measure ℝ).prod volume) := hg.integrableOn_Icc
  exact hi.mono_set fun _ hx => ⟨⟨hx.1.1.le,hx.2.1.le⟩,hx.1.2,hx.2.2⟩

theorem axis_limit (hc : ContDiff ℝ ∞ u) (hu : Function.Periodic u v) (hv : M v = period)
    (hr : Continuous (Function.uncurry r)) (he : ∀ x y, M (r x y) = y)
    (hstep : ∀ x y, r x (y+period) = r x y + v) (a b : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ =>
      (∫ x in a..b, ∫ y in (-1:ℝ)..ExactMidpoint.length n+1, den (cut M n u) k (r x y))/n)
      atTop (𝓝 (∫ x in a..b, ∫ y in (0:ℝ)..period, den u k (r x y))) := by
  let F (x : ℝ) := ∫ y in (0:ℝ)..period, den u k (r x y)
  let G (x : ℝ) := ends M u k (r x)
  have ih (x : ℝ) : Continuous (r x) := hr.comp (continuous_const.prodMk continuous_id)
  have hf : Continuous F := int_cont ((den_cont hc k).comp hr) per_pos.le
  have hg : Continuous G := by
    refine Continuous.add ?_ ?_
    · apply int_cont (g := fun x y => den (low M u) k (r x y)) _ (by norm_num)
      exact (den_cont (low_smooth hc M) k).comp hr
    · apply int_cont (g := fun x y => den (high M u) k (r x y)) _ (by norm_num)
      exact (den_cont (high_smooth hc M) k).comp hr
  have H := (tendsto_const_nhds (x := ∫ x in a..b, F x)).add
    ((tendsto_const_nhds (x := ∫ x in a..b, G x)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have U (x : ℝ) :
      (∫ y in (-1:ℝ)..ExactMidpoint.length n+1, den (cut M n u) k (r x y)) = n*F x + G x :=
    axis hc hu hv (ih x) (he x) (hstep x) n k
  have hf' : Continuous (fun x => (n:ℝ)* F x) := continuous_const.mul hf
  simp only [U]
  rw [intervalIntegral.integral_add (hf'.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, add_div, mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

def yrange (n : ℕ) := ExactMidpoint.length n+1
theorem yrange_ge (n : ℕ) : -1 ≤ yrange n := by unfold yrange; linarith [length_nonneg n]

def row (u : E → ℝ) (n k : ℕ) :=
  ∫ x in (0:ℝ)..period, ∫ y in (-1:ℝ)..yrange n, den (cut Y n u) k (xy x y)
def box (u : E → ℝ) (n l : ℕ) := cut X l (cut Y n u)

theorem xy_cont : Continuous (Function.uncurry xy) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous

theorem yx_cont : Continuous (Function.uncurry fun y x => xy x y) := xy_cont.comp continuous_swap

theorem step_y (x y : ℝ) : xy x (y+period) = xy x y + xy 0 period := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
  change (x,y+period) = (x+0,y+period)
  rw [add_zero]

theorem step_x (y x : ℝ) : xy (x+period) y = xy x y + xy period 0 := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective
  change (x+period,y) = (x+period,y+0)
  rw [add_zero]

theorem y_periodic (K B : ℕ) (t : ℝ) :
    Function.Periodic (waves K B t) (xy 0 period) := by
  intro z
  have hx : X (xy 0 period) = 0 := rfl
  have hy : Y (xy 0 period) = period := rfl
  simp only [waves,Pi.add_apply,Function.comp_apply,L_apply,map_add,hx,hy,add_zero,
    zero_add]
  rw [period,cos_add_nat_mul_two_pi]

theorem x_periodic (K B : ℕ) (t : ℝ) (n : ℕ) :
    Function.Periodic (cut Y n (waves K B t)) (xy period 0) := by
  intro z
  have hx : X (xy period 0) = period := rfl
  have hy : Y (xy period 0) = 0 := rfl
  simp only [cut,waves,Pi.add_apply,Function.comp_apply,L_apply,map_add,hx,hy,
    add_zero,mul_zero,sound]
  rw [period,mul_add (K:ℝ),cos_add_nat_mul_two_pi,cos_add_two_pi]

theorem rows (K B : ℕ) (t : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => row (waves K B t) n k / n)
      atTop (𝓝 (mass K B t k)) := by
  rw [mass,integral_prod _ (good_wave _ _ _ _)]
  simp only [V,← intervalIntegral.integral_of_le per_pos.le]
  exact axis_limit (waves_smooth K B t) (y_periodic K B t) (M := Y) rfl
    (r := xy) xy_cont (fun _ _ => rfl) step_y 0 period k

end Tilt
