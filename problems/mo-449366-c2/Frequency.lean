import Modes
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
On the period rectangle the two waves are orthogonal. Their squared
means do not depend on the phase. The exceptional set in the upper
bound has vanishing measure because the zeros of cosine are countable.
-/

def period := 2*π
theorem per_pos : 0 < period := by unfold period; positivity

variable {K B : ℕ}

theorem osc_mean (hB : 0 < B) (d : ℝ) :
    (∫ y in (0:ℝ)..period, cos (B*y+d)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos (x+d)) (by positivity : (B:ℝ) ≠ 0),
    intervalIntegral.integral_comp_add_right cos d,integral_cos,mul_zero,zero_add,add_comm]
  unfold period
  rw [sin_add_nat_mul_two_pi,sub_self,smul_zero]

theorem osc_sq (hB : 0 < B) (d : ℝ) :
    (∫ y in (0:ℝ)..period, cos (B*y+d)^2) = period / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos (x+d)^2) (by positivity : (B:ℝ) ≠ 0),
    intervalIntegral.integral_comp_add_right (fun x => cos x ^ 2) d,integral_cos_sq,
    mul_zero,zero_add,add_comm ((B:ℝ)*period) d,smul_eq_mul]
  unfold period
  rw [sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]
  field_simp
  ring

def quad (c a b : ℝ) := (a+b)^2+c*b^2

theorem side_mean (hB : 0 < B) (x t : ℝ) (m : ℕ) (c a : ℝ) :
    (∫ y in (0:ℝ)..period, quad c a (sideWave B t m x y)) =
      period*(a^2 + (1+c)*t^2/2) := by
  let g := fun y : ℝ => cos (B*y + (x+phase m))
  have hg : Continuous g := by unfold g; fun_prop
  have he (y : ℝ) : quad c a (sideWave B t m x y) =
      (a^2 + (2*a*t)*g y) + ((1+c)*t^2)*(g y)^2 := by
    unfold sideWave g quad
    rw [add_comm x ((B:ℝ)*y),add_assoc]
    ring
  simp only [he]
  have h1 : Continuous (fun y => a^2 + (2*a*t)*g y) := by fun_prop
  have h2 : Continuous (fun y => ((1+c)*t^2)*(g y)^2) := by fun_prop
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun y => (2*a*t)*g y) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  unfold g
  rw [osc_mean hB,osc_sq hB,smul_eq_mul]
  ring

theorem main_mean (hK : 0 < K) (m : ℕ) :
    (∫ x in (0:ℝ)..period, (mainWave K m x)^2) = (K:ℝ)^(2*m)*(period/2) := by
  simp only [mainWave,mul_pow]
  rw [intervalIntegral.integral_const_mul,osc_sq hK,Nat.mul_comm 2 m,pow_mul]

def V := volume.restrict (Ioc (0:ℝ) period)
instance : IsFiniteMeasure V := by unfold V; infer_instance
instance : NullSingletonClass V := by unfold V; infer_instance

def exc (K B : ℝ) (m : ℕ) (t x : ℝ) : ℝ :=
  if |mainWave K m x| ≤ (8*cap B m + 1)*t then big B m else 0

theorem big_nonneg (B : ℝ) (m : ℕ) : 0 ≤ big B m := by unfold big; positivity

theorem exc_integrable (K B : ℝ) (m : ℕ) (t : ℝ) : Integrable (exc K B m t) V := by
  let s := {x : ℝ | |mainWave K m x| ≤ (8*cap B m+1)*t}
  have hs : MeasurableSet s := isClosed_le
    (by unfold mainWave; fun_prop) continuous_const |>.measurableSet
  exact (integrable_const (big B m)).indicator hs

theorem exceptional (hK : 0 < K) (B : ℝ) (m : ℕ) :
    Tendsto (fun t => ∫ x, exc K B m t x ∂V) (𝓝 (0:ℝ)) (𝓝 0) := by
  let r := fun j : ℤ => ((2*j+1)*π/2 - phase m) / K
  have h : ∀ᵐ x ∂V, mainWave K m x ≠ 0 := by
    have hu : ∀ᵐ x ∂V, x ∉ range r := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using (countable_range r).measure_zero V
    filter_upwards [hu] with x hx
    apply mul_ne_zero (by positivity : (K:ℝ)^m ≠ 0)
    intro he
    obtain ⟨j,hj⟩ := Real.cos_eq_zero_iff.mp he
    exact hx ⟨j,(div_eq_iff (by positivity : (K:ℝ) ≠ 0)).mpr (by linarith only [hj])⟩
  have he := tendsto_integral_filter_of_dominated_convergence (μ := V)
    (F := exc K B m) (f := fun _ => 0) (l := 𝓝 (0:ℝ)) (fun _ => big B m)
    (Eventually.of_forall fun t => (exc_integrable _ _ _ t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,exc]
      split_ifs
      · exact le_of_eq (abs_of_nonneg (big_nonneg _ _))
      · rw [abs_zero]; exact big_nonneg _ _) (integrable_const _) (by
        filter_upwards [h] with x hx
        have h1 : Tendsto (fun t : ℝ => (8*cap B m+1)*t) (𝓝 0) (𝓝 0) := by
          simpa only [mul_zero,id_eq] using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul (8*cap B m+1)
        apply tendsto_const_nhds.congr'
        filter_upwards [h1.eventually (gt_mem_nhds (abs_pos.mpr hx))] with t ht
        rw [exc, if_neg (not_le.mpr ht)])
  simpa only [integral_zero] using he

end Tilt
