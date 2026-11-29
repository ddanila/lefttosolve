import OMAStatements.S_oeis_a387171
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace A387171
open OMA.S_oeis_a387171 Filter
open scoped Topology

private theorem tendsto_inv_side :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private noncomputable def floorRatio (d c n : ℕ) : ℝ := (((n+c)/d : ℕ) : ℝ)/(n : ℝ)

private theorem floorRatio_limit (d c : ℕ) (dpos : 0 < d) :
    Tendsto (floorRatio d c) atTop (𝓝 (1/(d : ℝ))) := by
  have err : Tendsto (fun n : ℕ => (((n+c)%d : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (g := fun n : ℕ => (d : ℝ)/(n : ℝ))
    · intro n
      positivity
    · intro n
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.mod_lt (n+c) dpos).le
    · simpa [div_eq_mul_inv] using tendsto_inv_side.const_mul (d : ℝ)
  have offset : Tendsto (fun n : ℕ => (c : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_side.const_mul (c : ℝ)
  have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h : Tendsto (fun n : ℕ =>
      (1+(c : ℝ)/(n : ℝ)-(((n+c)%d : ℕ) : ℝ)/(n : ℝ))/(d : ℝ))
      atTop (𝓝 (1/(d : ℝ))) := by
    simpa using ((one.add offset).sub err).div_const (d : ℝ)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have d0 : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt dpos)
  have mass := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div (n+c) d)
  push_cast at mass
  unfold floorRatio
  field_simp
  linarith

private noncomputable def normalizedGrowth (v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (u, f40, f30, f20, f41, f31) := v
  (144/85) * (-5*u^3 + 1421/144*u^2 - 35/6*u + 139/144 -
    f40*u^2/4 + (-u^2+2/3*u)*f30 + (-27/8*u^2+29/8*u-3/4)*f20 -
    f41*u^2/4 + (-2/3*u^2+u/3)*f31)

theorem floor_normalized_limit :
    Tendsto (fun n : ℕ => (closedForm n : ℝ)/((85/144 : ℝ)*(n : ℝ)^3)) atTop (𝓝 1) := by
  have coordinates := tendsto_inv_side.prodMk_nhds
    ((floorRatio_limit 4 0 (by decide)).prodMk_nhds
      ((floorRatio_limit 3 0 (by decide)).prodMk_nhds
        ((floorRatio_limit 2 0 (by decide)).prodMk_nhds
          ((floorRatio_limit 4 1 (by decide)).prodMk_nhds (floorRatio_limit 3 1 (by decide))))))
  have cont : Continuous normalizedGrowth := by
    unfold normalizedGrowth
    fun_prop
  have approach := (cont.tendsto (0, 1/4, 1/3, 1/2, 1/4, 1/3)).comp coordinates
  have atLimit : normalizedGrowth (0, 1/4, 1/3, 1/2, 1/4, 1/3) = 1 := by
    norm_num [normalizedGrowth]
  rw [atLimit] at approach
  apply approach.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Function.comp_apply, normalizedGrowth, floorRatio, closedForm]
  push_cast
  field_simp
  ring

theorem leading_asymptotic_of_floor (floor : ∀ n ≥ 1, (a n : ℚ) = closedForm n) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n => (85/144 : ℝ) * (n : ℝ)^3) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have positive : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  · apply floor_normalized_limit.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have eq : (a n : ℝ) = (closedForm n : ℝ) := by exact_mod_cast floor n hn
    exact congrArg (fun x : ℝ => x/((85/144 : ℝ)*(n : ℝ)^3)) eq.symm

#print axioms leading_asymptotic_of_floor

end A387171
