import Projection
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Use an integer longitudinal frequency K and longitudinal frequency 1
with a large transverse integer B. Each derivative is a sum of the
two tensors studied above. The scalar coefficients are orthogonal
on every integral number of periods.
-/
variable {m : ℕ} {B t K : ℝ}

def phase (m : ℕ) := (m:ℝ)*(π/2)
def sound (K : ℝ) (x : ℝ) := cos (K*x)
def waves (K B t : ℝ) : E → ℝ :=
  (sound K ∘ X) + ((fun x => t * cos x) ∘ L B)

def mainWave (K : ℝ) (m : ℕ) (x : ℝ) := K^m*cos (K*x+phase m)
def sideWave (B t : ℝ) (m : ℕ) (x y : ℝ) := t*cos (x+B*y+phase m)

theorem sound_smooth (K : ℝ) : ContDiff ℝ ∞ (sound K) := by
  unfold sound
  fun_prop

theorem waves_smooth (K B t : ℝ) : ContDiff ℝ ∞ (waves K B t) := by
  unfold waves
  exact ((sound_smooth K).comp X.contDiff).add ((contDiff_const.mul contDiff_cos).comp
    (L B).contDiff)

theorem sound_iter (K : ℝ) (m : ℕ) : iteratedDeriv m (sound K) = mainWave K m := by
  induction m with
  | zero =>
    funext x
    simp [mainWave,phase,sound]
  | succ m ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have H := ((hasDerivAt_cos (K*x+phase m)).comp x
      (((hasDerivAt_id' x).const_mul K).add_const (phase m))).const_mul (K^m)
    simp only [Function.comp_apply] at H
    change deriv (fun z => K^m * cos (K*z+phase m)) x = _
    rw [H.deriv,mainWave,show phase (m+1) = phase m+π/2 by unfold phase;push_cast;ring,
      ← add_assoc,cos_add_pi_div_two,pow_succ]
    ring

theorem tensors (K B t : ℝ) (m : ℕ) (z : E) :
    Pattern B (mainWave K m (X z)) (sideWave B t m (X z) (Y z))
      (iteratedFDeriv ℝ m (waves K B t) z) := by
  intro v
  have ha := sound_smooth K
  have hb : ContDiff ℝ ∞ (fun x : ℝ => t * cos x) := contDiff_const.mul contDiff_cos
  have h1 := (ha.comp X.contDiff)
  have h2 := hb.comp (L B).contDiff
  have hc : iteratedDeriv m cos = fun x => cos (x+phase m) := by
    have h := sound_iter 1 m
    unfold sound mainWave at h
    simpa only [one_mul,one_pow] using h
  rw [waves,iteratedFDeriv_add (contDiff_infty.mp h1 m) (contDiff_infty.mp h2 m),
    Pi.add_apply,add_apply,
    X.iteratedFDeriv_comp_right (contDiff_infty.mp ha m) z le_rfl,
    (L B).iteratedFDeriv_comp_right (contDiff_infty.mp hb m) z le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, sound_iter,
    iteratedDeriv_const_mul_field,hc, L_apply]
  simp only [smul_eq_mul,sideWave]
  ring

def density (K B t : ℝ) (m : ℕ) (x y : ℝ) := (D (waves K B t) m (xy x y))^2

theorem dens_cont (K B t : ℝ) (m : ℕ) :
    Continuous (fun z : ℝ × ℝ => density K B t m z.1 z.2) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  exact ((cont (waves_smooth K B t) m).comp e.continuous).pow 2

theorem sandwich {K B : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (hm : 0 < m) (x y : ℝ) :
    let a := mainWave K m x
    let b := sideWave B t m x y
    (a+b)^2 + (B*b)^2 ≤ density K B t m x y ∧
    density K B t m x y ≤ ((a+b)^2 + 9 * (cost B m)^2 * b^2) +
      (if |a| ≤ (8*cap B m + 1)*t then big B m * t^2 else 0) := by
  have hb : |sideWave B t m x y| ≤ t := by
    rw [sideWave,abs_mul,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht (abs_cos_le_one _)
  have H := tensors K B t m (xy x y)
  exact ⟨tensor_lower hm H,combined hm hB H hb⟩

end Tilt
