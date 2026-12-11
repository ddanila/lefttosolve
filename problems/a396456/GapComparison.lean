import Mathlib

open Filter Asymptotics
open scoped Topology

namespace A396456

/-- A logarithmic loss cannot make a gap of nearly linear size short enough
to lie in an interval of a fixed sublinear power. -/
theorem eventual_gap_separation {c theta exponent : ℝ} (hc : 0 < c) (htheta : theta < 1) :
    ∀ᶠ y : ℝ in atTop, y ^ theta < c * (y / (Real.log y) ^ exponent) := by
  have hs := (isLittleO_log_rpow_rpow_atTop exponent
    (sub_pos.mpr htheta)).bound (show 0 < c/2 by positivity)
  filter_upwards [hs, eventually_gt_atTop (1 : ℝ)] with y hy hy1
  have hy0 : 0 < y := by linarith
  have hlog : 0 < (Real.log y) ^ exponent := Real.rpow_pos_of_pos (Real.log_pos hy1) _
  have hpow : 0 < y ^ (1-theta) := Real.rpow_pos_of_pos hy0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog, abs_of_pos hpow] at hy
  have hlt : (Real.log y) ^ exponent < c * y ^ (1-theta) :=
    hy.trans_lt (mul_lt_mul_of_pos_right (by linarith) hpow)
  have hmul := mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hy0 theta)
  have heq : y ^ theta * y ^ (1-theta) = y := by
    rw [← Real.rpow_add hy0, show theta+(1-theta)=1 by ring, Real.rpow_one]
  rw [← mul_assoc, mul_comm (y ^ theta) c, mul_assoc, heq] at hmul
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ hlog).mpr hmul

#print axioms eventual_gap_separation

end A396456
