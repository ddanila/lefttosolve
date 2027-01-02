module

public import ReflectedPrimes.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Algebra.BigOperators.Module

@[expose] public section

open Filter Asymptotics Finset Reflected
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace SquareRatio

/-- The arithmetic mean, with indices 1 through n. -/
def mean (f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ range n, f (i+1)) / n

def ln (n : ℕ) := log n
def ll (n : ℕ) := log (log n)

theorem tn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
theorem tl : Tendsto ln atTop atTop := Real.tendsto_log_atTop.comp tn
theorem tll : Tendsto ll atTop atTop := Real.tendsto_log_atTop.comp tl

theorem ldiv : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tn

theorem lldiv : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tl

theorem mean_log : Tendsto (fun n : ℕ => mean ln n - log n) atTop (𝓝 (-1)) := by
  have up := ((ldiv.add tn.inv_tendsto_atTop).sub (tendsto_const_nhds (x := (1:ℝ))))
  rw [zero_add, zero_sub] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := Real.le_sum_log_nat n
    rw [Real.sum_log_eq_log_factorial, ← Real.sum_log_add_one_eq_log_factorial] at h
    simp only [mean, ln, Nat.cast_add, Nat.cast_one]
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := Real.sum_log_le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial, ← Real.sum_log_add_one_eq_log_factorial] at h
    simp only [mean, ln, Nat.cast_add, Nat.cast_one, Pi.inv_apply]
    field_simp
    linarith

theorem sum_gap (n : ℕ) : ∑ i ∈ range n, (log n - log (i+1 : ℝ)) ≤ n := by
  have h := Real.le_sum_log_nat n
  rw [Real.sum_log_eq_log_factorial, ← Real.sum_log_add_one_eq_log_factorial] at h
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith

theorem loglog_step {i n : ℕ} (hi : 1 < i) (hin : i ≤ n) {e : ℝ}
    (he : 0 < e) (hie : e⁻¹ ≤ log i) :
    |ll i - ll n| ≤ e * (log n - log i) := by
  have ip := Real.log_pos (show (1:ℝ) < i by exact_mod_cast hi)
  have ile := Real.log_le_log (by positivity : 0 < (i : ℝ)) (by exact_mod_cast hin : (i:ℝ) ≤ n)
  have h := Real.log_le_sub_one_of_pos (div_pos (ip.trans_le ile) ip)
  rw [Real.log_div (ip.trans_le ile).ne' ip.ne'] at h
  have h' : (log i)⁻¹ ≤ e := by
    simpa using one_div_le_one_div_of_le (inv_pos.mpr he) hie
  rw [ll, ll, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ip ile))]
  refine h.trans ?_
  calc
    _ = (log i)⁻¹ * (log n - log i) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr ile)

/-- For each fixed ε > 0 compare the log-log difference with ε times
the ordinary log difference. Split where log i = (log n)/2. -/
theorem flat (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 1 ≤ i → i ≤ n →
      |ll i - ll n| ≤ e * (log n - log i) := by
  let c := |log (log 2)|
  have h : Tendsto (fun n : ℕ => ll n / log n + c / log n) atTop (𝓝 0) := by
    simpa only [add_zero,ll,ln] using lldiv.add ((tendsto_const_nhds (x := c)).div_atTop tl)
  filter_upwards [h.eventually_lt_const (show 0 < e / 2 by positivity),
    tll.eventually_ge_atTop 0, tl.eventually_ge_atTop (2 * e⁻¹),
    eventually_ge_atTop 2] with n hn hn' hne n2
  have lp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast n2)
  rw [← add_div, div_lt_iff₀ lp] at hn
  change 2 * e⁻¹ ≤ log n at hne
  intro i hi hin
  by_cases hbig : log n ≤ 2 * log i
  · have i2 : 1 < i := by
      by_contra! hle
      have hi' : i = 1 := by omega
      simp [hi'] at hbig
      exact lp.not_ge hbig
    exact loglog_step i2 hin he (by linarith)
  have bd : -c ≤ ll i ∧ ll i ≤ ll n := by
    rcases hi.eq_or_lt with rfl | gi
    · rw [show ll 1 = 0 by simp [ll]]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), hn'⟩
    have i2 := Real.log_pos (show (1:ℝ) < i by exact_mod_cast gi)
    exact ⟨(neg_abs_le (log (log 2))).trans (Real.log_le_log (Real.log_pos (by norm_num))
      (Real.log_le_log (by norm_num) (by exact_mod_cast gi))),
      Real.log_le_log i2 (Real.log_le_log (by positivity) (by exact_mod_cast hin))⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr bd.2)]
  linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hbig) he, bd.1]

theorem mean_loglog : Tendsto (fun n : ℕ => mean ll n - ll n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_gt_atTop 0, flat (ε / 2) (half_pos he)] with n hn h
  have hn' : 0 < (n : ℝ) := by positivity
  have E : mean ll n - ll n = (∑ i ∈ range n, (ll (i + 1) - ll n)) / n := by
    rw [mean, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [Real.dist_eq, sub_zero, E, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  calc
    _ ≤ ∑ i ∈ range n, |ll (i+1) - ll n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range n, ε/2 * (log n - log (i+1 : ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      simpa only [Nat.cast_add, Nat.cast_one] using h (i+1) (by omega) (mem_range.mp hi)
    _ ≤ ε/2 * n := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_gap n) (by positivity)
    _ < ε * n := mul_lt_mul_of_pos_right (by linarith) hn'

end SquareRatio
