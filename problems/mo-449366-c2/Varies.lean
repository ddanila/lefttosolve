import EveryProfile
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Mixed
open Tilt Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Continuity in the exponent for all derivatives of a smooth compact input.
A sum of two nearby powers dominates across each positive exponent.
-/

variable {f : E → ℝ} {x : ℝ}

theorem varies (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (k : ℕ) (hx : 0 < x) : ContinuousAt (fun p => Q p f k) x := by
  let F : ℝ → E → ℝ := fun p z => ‖D f k z‖ ^ p
  have hc {p : ℝ} (hp : 0 < p) : Continuous (F p) :=
    (cont hf k).norm.rpow_const (fun _ => Or.inr hp.le)
  have hi {p : ℝ} (hp : 0 < p) : Integrable (F p) volume :=
    (hc hp).integrable_of_hasCompactSupport ((supp hs k).norm.rpow_const hp.ne')
  have hx' : 0 < x/2 := by linarith
  have hx'' : 0 < 2*x := by linarith
  have hd : ContinuousAt (fun p => ∫ z, F p z) x := by
    refine continuousAt_of_dominated (bound := F (x/2) + F (2*x)) ?_ ?_
      ((hi hx').add (hi hx'')) ?_
    · filter_upwards [lt_mem_nhds hx] with p hp
      exact (hc hp).aestronglyMeasurable
    · filter_upwards [lt_mem_nhds (show x/2 < x by linarith),
        gt_mem_nhds (show x < 2*x by linarith)] with p hl hu
      refine Eventually.of_forall fun z => ?_
      change x/2 < p at hl
      change p < 2*x at hu
      rw [Pi.add_apply,Real.norm_eq_abs]
      unfold F
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      rcases le_total ‖D f k z‖ 1 with h|h
      · exact le_add_of_le_of_nonneg
          (Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) h hl.le
            (fun _ hz => absurd hz (hx'.trans hl).ne')) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le h hu.le)
    · exact Eventually.of_forall fun z =>
        continuousAt_const.rpow continuousAt_id (Or.inr hx)
  have ht := hd.rpow (continuousAt_id.inv₀ hx.ne') (Or.inr (inv_pos.mpr hx))
  refine ht.congr ?_
  filter_upwards [lt_mem_nhds hx] with p hp
  change 0 < p at hp
  rw [Q,lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top (cont hf k).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  rfl

end Mixed
