import Cylinder

/-!
Extending a function of one variable by a long flat factor preserves
all derivative norm ratios in the limit. No multidimensional integration
formula for the operator norm itself is needed.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Plane
open ExactMidpoint OMA.S_mo_449366_c2

variable {g : ℝ → ℝ} {p : ℝ}

def flat (n : ℕ) := clip n (fun _ => 1)
def strip (g : ℝ → ℝ) (n : ℕ) := prod g (flat n)
def factor (p : ℝ) (k : ℕ) := if k = 0 then (2*π)^(1/p) else 0

theorem flat_smooth (n : ℕ) : ContDiff ℝ ∞ (flat n) := clip_smooth contDiff_const n
theorem flat_compact (n : ℕ) : HasCompactSupport (flat n) := clip_compact n _

theorem flat_limit (hp : 0 < p) (k : ℕ) :
    Tendsto (fun n : ℕ => N p (flat n) k / (n:ℝ)^(1/p)) atTop (𝓝 (factor p k)) := by
  have H := limit (g := fun _ => 1) hp contDiff_const (fun _ => rfl) k
  have h : moment p (iteratedDeriv k (fun _ => 1)) = if k = 0 then 2*π else 0 := by
    rcases k with _|k
    · simp [moment]
    · rw [iteratedDeriv_succ']
      simp [moment, Real.zero_rpow hp.ne']
  rw [h] at H
  have hn : (0:ℝ) ≤ 1/p := by positivity
  have e := H.rpow_const (p := 1/p) (Or.inr hn)
  have he : (if k = 0 then 2*π else 0) ^ (1/p) = factor p k := by
    unfold factor
    split_ifs
    · rfl
    · exact Real.zero_rpow (by positivity)
  rw [he] at e
  apply e.congr
  intro n
  rw [Real.div_rpow (energy_nonneg _ _) (by positivity)]
  change energy p (iteratedDeriv k (flat n)) ^ (1/p) / _ = _
  rw [← norm_power hp (flat_smooth n),← Real.rpow_mul (by exact lpNorm_nonneg),
    mul_one_div_cancel hp.ne',Real.rpow_one]

theorem N_shift (p : ℝ) (g : ℝ → ℝ) (j : ℕ) : N p (deriv g) j = N p g (j+1) := by
  rw [N,N,iter_norm,iter_norm,iteratedDeriv_succ']

theorem normalized (hp : 1 ≤ p) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (j k : ℕ) :
    Tendsto (fun n : ℕ => Q p (prod g (iteratedDeriv k (flat n))) j / (n:ℝ)^(1/p))
      atTop (𝓝 (N p g j * factor p k)) := by
  have h0 := lt_of_lt_of_le zero_lt_one hp
  induction j generalizing g k with
  | zero =>
    apply ((flat_limit h0 k).const_mul (N p g 0)).congr
    intro n
    rw [Q_base h0 hg (smooth_iter (flat_smooth n) k),← mul_div_assoc]
    have hn : N p (iteratedDeriv k (flat n)) 0 = N p (flat n) k := by
      rw [N,N,iter_norm,iter_norm,iteratedDeriv_zero]
    rw [hn]
  | succ j ih =>
    have H := ih (contDiff_infty_iff_deriv.mp hg).2 hs.deriv k
    rw [N_shift] at H
    have H' := ih hg hs (k+1)
    rw [show factor p (k+1) = 0 by simp [factor],mul_zero] at H'
    have U := H.add H'
    rw [add_zero] at U
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le H U
    · intro n
      have hh := smooth_iter (flat_smooth n) k
      have ht := compact_iter (flat_compact n) k
      exact div_le_div_of_nonneg_right (Q_bounds hp hg hs hh ht j).1 (by positivity)
    · intro n
      have hh := smooth_iter (flat_smooth n) k
      have ht := compact_iter (flat_compact n) k
      simp only [← add_div,iteratedDeriv_succ (n := k)]
      exact div_le_div_of_nonneg_right (Q_bounds hp hg hs hh ht j).2 (by positivity)

theorem strip_limit (hp : 1 ≤ p) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (j : ℕ) :
    Tendsto (fun n : ℕ => Q p (strip g n) j / (n:ℝ)^(1/p))
      atTop (𝓝 (N p g j * (2*π)^(1/p))) := by
  simpa only [factor,if_true,strip,iteratedDeriv_zero] using normalized hp hg hs j 0

theorem transport (hp : 1 ≤ p) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    {j m : ℕ} (hm : j < m) (hr : Reverse p j m g) :
    ∀ᶠ n in atTop, Q p (strip g n) 0 ^ (m-j) * Q p (strip g n) m ^ j <
      Q p (strip g n) j ^ m := by
  have H := strip_limit hp hg hs
  have ht := (((H 0).pow (m-j)).mul ((H m).pow j)).eventually_lt ((H j).pow m) (by
    rw [mul_pow,mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hm.le]
    exact mul_lt_mul_of_pos_right hr (by positivity))
  filter_upwards [ht,eventually_gt_atTop 0] with n he hn
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel hm.le] at he
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < ((n:ℝ) ^ (1/p))^m)).mp he

end Plane
