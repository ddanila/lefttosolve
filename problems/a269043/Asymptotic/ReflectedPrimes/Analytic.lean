module

public import ReflectedPrimes.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics

@[expose] public section

open Filter Asymptotics Finset
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace Reflected

/-! Transfer the exponential error term from psi to theta. -/

def scale (b x : ℝ) := exp (b * sqrt (log x))

theorem scale_pos (b x : ℝ) : 0 < scale b x := Real.exp_pos _

theorem scale_increases {b : ℝ} (hb : 0 < b) : Tendsto (scale b) atTop atTop :=
  Real.tendsto_exp_atTop.comp
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hb)

theorem scale_sq (b x : ℝ) : scale b x ^ 2 = scale (2*b) x := by
  simp only [scale, pow_two, ← Real.exp_add]
  congr 1
  ring

theorem scale_four (b x : ℝ) : scale b x ^ 4 = scale (4*b) x := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, scale_sq, scale_sq]
  ring_nf

theorem scale_small (b : ℝ) : ∀ᶠ x : ℝ in atTop, scale b x ≤ x := by
  filter_upwards [eventually_gt_atTop 1,
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop b] with x hx h
  have hn := (Real.log_pos hx).le
  have hm := mul_le_mul_of_nonneg_right (show b ≤ sqrt (log x) from h) (Real.sqrt_nonneg (log x))
  rw [Real.mul_self_sqrt hn] at hm
  exact (Real.exp_le_exp.mpr hm).trans_eq (Real.exp_log (by linarith))

theorem scale_log {b : ℝ} (hb : 0 < b) (C : ℝ) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, C * (log x)^k ≤ scale b x := by
  have hs := scale_increases hb
  filter_upwards [hs.eventually (TauCeti.Real.eventually_const_mul_log_pow_le C b⁻¹ (2*k)),
    eventually_gt_atTop 1] with x h hx
  have e : b⁻¹ * log (scale b x) = sqrt (log x) := by
    rw [scale, Real.log_exp, inv_mul_cancel_left₀ hb.ne']
  rw [pow_mul, e, Real.sq_sqrt (Real.log_pos hx).le] at h
  exact h

theorem theta_estimate : ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| * scale δ x ≤ x := by
  obtain ⟨c,hc,C,hC⟩ := Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let δ := c/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have sc := scale_increases hd
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_ge_atTop 3, sc.eventually_ge_atTop (2*C),
    sc.eventually_ge_atTop (2*D), scale_small (4*δ)] with x hx lC lD small
  have xp : 0 ≤ x := by linarith
  have hp := scale_pos δ x
  have hψ := hC x hx
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, ← show scale c x = exp (c * sqrt (log x)) from rfl,
    show c = 2*δ by dsimp [δ]; ring, ← scale_sq] at hψ
  have psi_err : |Chebyshev.psi x - x| * scale δ x ≤ x / 2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [(le_div_iff₀ (by positivity : 0 < scale δ x ^ 2)).mp hψ,
      mul_le_mul_of_nonneg_right lC xp]
  rw [← scale_four] at small
  have close : |Chebyshev.psi x - Chebyshev.theta x| * scale δ x ≤ x / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))]
    have a : scale δ x ^ 2 ≤ sqrt x := by
      apply (Real.le_sqrt (sq_nonneg _) xp).mpr
      rw [← pow_mul]
      exact small
    have e : 2*D * scale δ x ≤ sqrt x :=
      (mul_le_mul_of_nonneg_right lD hp.le).trans (by rw [← sq]; exact a)
    linarith only [mul_le_mul_of_nonneg_right (hD x) hp.le,
      mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg x), Real.mul_self_sqrt xp]
  have z : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - Chebyshev.theta x| + |Chebyshev.psi x - x| := by
    rw [abs_sub_comm (Chebyshev.psi x) (Chebyshev.theta x)]
    exact abs_sub_le _ _ _
  linarith only [mul_le_mul_of_nonneg_right z hp.le, psi_err, close]

end Reflected
