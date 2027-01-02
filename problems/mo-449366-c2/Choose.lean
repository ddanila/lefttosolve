import Mass
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Choose K = 4m and B = K^m, where m is the largest derivative order.
Divide the squared means by K^(2j) and compare all of them to the
same level. Both endpoints fall below it, all interior means exceed it.
-/

def band (m : ℕ) := 4*m
def tilt (m : ℕ) := (band m)^m
def level (m : ℕ) (t : ℝ) := area * (1+(band m:ℝ)^2*t^2)
def osc (m : ℕ) (t : ℝ) (j : ℕ) := mass (band m) (tilt m) t j

variable {m j : ℕ} {t : ℝ}

theorem band_pos (hm : 0 < m) : 0 < band m := by unfold band; omega
theorem tilt_pos (hm : 0 < m) : 0 < tilt m := pow_pos (band_pos hm) _
theorem band_gt (hm : 0 < m) : 1 < (band m : ℝ)^2 :=
  one_lt_pow₀ (by exact_mod_cast (show 1 < band m by unfold band; omega)) (by decide)
theorem level_pos (m : ℕ) (t : ℝ) : 0 < level m t := mul_pos area_pos (by positivity)
theorem below (hm : 0 < m) (ht : 0 < t) : osc m t 0 < level m t := by
  rw [osc,mass_zero (band_pos hm) (tilt_pos hm),level]
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (lt_mul_of_one_lt_left (sq_pos_of_pos ht) (band_gt hm)) _) area_pos

theorem upper (hm : 0 < m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), osc m t m ≤ level m t * (band m:ℝ)^(2*m) := by
  filter_upwards [eventual_hi (band_pos hm) (tilt_pos hm) hm] with t he
  have hc : (1:ℝ) ≤ (tilt m:ℝ)^2 := one_le_pow₀ (by exact_mod_cast tilt_pos hm)
  have heq : (band m:ℝ)^(2*m) = (tilt m:ℝ)^2 := by
    rw [tilt,Nat.cast_pow,← pow_mul,Nat.mul_comm]
  have hw : 2+9*(cost (tilt m) m)^2 ≤ (band m:ℝ)^2 * (tilt m:ℝ)^2 := by
    have hu : (1:ℝ) ≤ (m:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hm)
    have h := mul_le_mul hu hc (by norm_num) (by positivity)
    rw [cost, show (band m:ℝ) = 4*m by simp [band]]
    linarith only [h]
  refine he.trans ?_
  unfold level
  rw [heq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ area_pos.le
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg t)]

theorem above (hj : 0 < j) (hm : j < m) (ht : 0 < t) :
    level m t * (band m:ℝ)^(2*j) < osc m t j := by
  have hz := hj.trans hm
  have hb : (1:ℝ) ≤ band m := by exact_mod_cast band_pos hz
  have he : (band m:ℝ)^2 * (band m:ℝ)^(2*j) < 1+(tilt m:ℝ)^2 := by
    rw [← pow_add,tilt,Nat.cast_pow,← pow_mul]
    exact lt_of_le_of_lt (pow_le_pow_right₀ hb (by omega)) (lt_one_add _)
  have H := mass_lo (band_pos hz) (tilt_pos hz) ht.le hj
  apply lt_of_lt_of_le _ H
  rw [level,mul_assoc]
  apply mul_lt_mul_of_pos_left _ area_pos
  linarith only [mul_lt_mul_of_pos_right he (sq_pos_of_pos ht)]

theorem nonnegative (K B : ℕ) (t : ℝ) (k : ℕ) : 0 ≤ mass K B t k :=
  integral_nonneg fun _ => sq_nonneg _

theorem core (hm : 0 < m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, 0 < j → j < m →
      osc m t 0 ^ (m-j) * osc m t m ^ j < osc m t j ^ m := by
  filter_upwards [upper hm,self_mem_nhdsWithin] with t hu ht
  change 0 < t at ht
  intro j hj hjm
  have hp := level_pos m t
  have hK : 0 < (band m:ℝ) := by exact_mod_cast band_pos hm
  have left := pow_le_pow_left₀ (nonnegative _ _ _ _) (below hm ht).le (m-j)
  have right := pow_le_pow_left₀ (nonnegative _ _ _ _) hu j
  refine lt_of_le_of_lt (mul_le_mul left right (pow_nonneg (nonnegative _ _ _ _) _)
    (pow_nonneg hp.le _)) ?_
  apply lt_of_eq_of_lt _ (pow_lt_pow_left₀ (above hj hjm ht) (by positivity) hm.ne')
  rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hjm.le,mul_pow,← pow_mul,← pow_mul]
  rw [show 2*m*j = 2*j*m by ring]

end Tilt
