module

public import TauCeti.NumberTheory.SelbergSieve.BrunTitchmarsh
public import SquareRatio.Average

@[expose] public section

open Filter Asymptotics Finset Reflected
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace SquareRatio

/-- The window length c p_n measured in units of its own mean log. -/
theorem width {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * p n / log (c * p n) / n) atTop (𝓝 c) := by
  have lp : Tendsto (fun n => log (p n)) atTop atTop := Real.tendsto_log_atTop.comp tp
  have h : Tendsto (fun n => log (c * p n) / log (p n)) atTop (𝓝 1) := by
    have e := ((tendsto_const_nhds (x := log c)).div_atTop lp).add
      (tendsto_const_nhds (x:=(1:ℝ)))
    rw [zero_add] at e
    apply e.congr'
    filter_upwards [lp.eventually_gt_atTop 0] with n hn
    rw [Real.log_mul hc.ne' (p_pos n).ne']
    field_simp
  have v : (fun n => p n / log (p n)) ~[atTop] (fun n : ℕ => (n:ℝ)) := by
    apply (Nat.isEquivalent_primeCounting.comp_tendsto tp).symm.congr_right
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, p, prime, Nat.floor_natCast,
      Nat.primeCounting_nth_prime, Nat.sub_add_cancel hn]
  have r : Tendsto (fun n : ℕ => p n / log (p n) / n) atTop (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp v
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne'
  have q := (r.div h one_ne_zero).const_mul c
  rw [div_one,mul_one] at q
  apply q.congr'
  filter_upwards [lp.eventually_gt_atTop 0, (tp.const_mul_atTop hc).eventually_gt_atTop 1,
    eventually_gt_atTop 0] with n hn hn' h0
  have hc' := Real.log_pos hn'
  simp only [Pi.div_apply]
  field_simp

theorem errBT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => log (log (3 * (c*p n))) / log (c*p n)) atTop (𝓝 0) := by
  have hy := tp.const_mul_atTop hc
  have l := Real.tendsto_log_atTop.comp hy
  have lt := Real.tendsto_log_atTop.comp (hy.const_mul_atTop (show (0:ℝ) < 3 by norm_num))
  have side := ((tendsto_const_nhds (x := log 3)).div_atTop l).add
    (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at side
  have side' : Tendsto (fun n => log (3 * (c*p n)) / log (c*p n)) atTop (𝓝 1) := by
    apply side.congr'
    filter_upwards [l.eventually_gt_atTop 0] with n hn
    have h := p_pos n
    simp only [Function.comp_apply] at hn ⊢
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity)]
    field_simp
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lt).mul side'
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [lt.eventually_gt_atTop 0, l.eventually_gt_atTop 0] with n hn hn'
  simp only [Function.comp_apply, id_eq, ← mul_assoc] at hn hn' ⊢
  field_simp

theorem bounded (C : ℝ) {c : ℝ} (hc : 0 < c) (h1 : c < 1) :
    ∀ᶠ n : ℕ in atTop, 2 * (c*p n) / log (c*p n)
        + C * (c*p n) * log (log (3 * (c*p n))) / log (c*p n) ^ 2 < 2*n := by
  have h := ((tendsto_const_nhds (x := (2:ℝ))).add
    ((errBT hc).const_mul C)).mul (width hc)
  rw [mul_zero,add_zero] at h
  filter_upwards [h.eventually_lt_const (show 2*c < 2 by linarith),
    eventually_gt_atTop 0, (tp.const_mul_atTop hc).eventually_gt_atTop 1] with n hn hn' hp
  have hg := Real.log_pos hp
  rw [← div_lt_iff₀ (by positivity : 0 < (n : ℝ))]
  apply lt_of_eq_of_lt _ hn
  field_simp

theorem rank {n : ℕ} (hn : 0 < n) :
    Nat.primeCounting ⌊p n⌋₊ = n := by
  rw [p,prime,Nat.floor_natCast,Nat.primeCounting_nth_prime,Nat.sub_add_cancel hn]

/-- Every sufficiently late individual ratio exceeds c, for each c below 1. -/
theorem lower (c : ℝ) (hc : c < 1) : ∀ᶠ n in atTop, c < ratio n := by
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hc (show (0 : ℝ) < 1 by norm_num))
  have dp := (le_max_right _ _).trans_lt hd
  obtain ⟨C,_,bt⟩ := TauCeti.exists_primeCounting_floor_add_sub_le_two_mul_div_log_add
  filter_upwards [bounded C dp hd', (tp.const_mul_atTop dp).eventually_gt_atTop 1,
    eventually_gt_atTop 0] with n hg hy hn
  refine ((le_max_left _ _).trans_lt hd).trans ?_
  rw [ratio,lt_div_iff₀ (p_pos n)]
  by_contra! h
  have hxy : p ((n+1)^2) ≤ p (n^2) + d*p n := by linarith
  have monot := Nat.monotone_primeCounting (Nat.floor_mono hxy)
  rw [rank (by positivity)] at monot
  have h' := (bt (p (n^2)) (d*p n) hy).trans_lt hg
  rw [rank (by positivity)] at h'
  have k := Nat.cast_le (α := ℝ) |>.mpr monot
  push_cast at k h'
  linarith

end SquareRatio
