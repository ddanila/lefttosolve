module

public import SquareRatio.MeanLog

@[expose] public section

open Filter Asymptotics Finset Reflected
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace SquareRatio

/-- The rank convention in both OEIS statements is one-based. -/
theorem tp : Tendsto p atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [p, prime, Nat.add_sub_cancel] using Nat.tendsto_nth_prime_atTop

theorem p_equiv : p ~[atTop] (fun n : ℕ => (n:ℝ) * log n) := by
  apply IsEquivalent.of_div_log (v := fun n : ℕ => (n : ℝ)) tp
  apply (Nat.isEquivalent_primeCounting.comp_tendsto tp).symm.congr_right
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, p, prime, Nat.floor_natCast,
    Nat.primeCounting_nth_prime, Nat.sub_add_cancel hn]

theorem pnt : Tendsto (fun n : ℕ => p n / (n * log n)) atTop (𝓝 1) := by
  have hn : ∀ᶠ n : ℕ in atTop, (n:ℝ) * log n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    positivity
  exact (isEquivalent_iff_tendsto_one hn).mp p_equiv

theorem logp : Tendsto (fun n : ℕ => log (p n) - log n - ll n) atTop (𝓝 0) := by
  have ht := pnt.log one_ne_zero
  rw [Real.log_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have l := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  rw [Real.log_div (p_pos n).ne' (by positivity), Real.log_mul (by positivity) l.ne', ll]
  ring

/-- At every large rank k, theta(p_k) - p_k = O(k/(log k)^2). -/
theorem small : ∀ᶠ n : ℕ in atTop,
    |theta n - p n| * (log n)^2 ≤ n := by
  obtain ⟨b,hb,h⟩ := theta_estimate
  filter_upwards [tp.eventually h, tn.eventually (scale_log hb 8 3),
    rank_uniform, eventually_gt_atTop 1] with n ht hlog hw hn
  obtain ⟨_,u,l,_⟩ := hw n (by omega) (by omega)
  have h1 := (show (1:ℝ) < n by exact_mod_cast hn)
  have h2 := Real.log_pos h1
  apply le_of_mul_le_mul_right _ (show 0 < 8 * log n by positivity)
  have e : 8 * log n ^ 3 ≤ scale b (p n) :=
    hlog.trans (scale_mono hb (zero_lt_one.trans h1) l)
  calc
    _ = |theta n - p n| * (8 * log n ^ 3) := by ring
    _ ≤ |theta n - p n| * scale b (p n) := by gcongr
    _ ≤ p n := ht
    _ ≤ 8 * n * log n := u
    _ = _ := by ring

theorem theta_to_prime : Tendsto (fun n : ℕ => (p n - theta n) / n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hi := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tl).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hi
  filter_upwards [small, eventually_gt_atTop 1] with n hn h
  have h1 := (show (1:ℝ) < n by exact_mod_cast h)
  have h2 := Real.log_pos h1
  simp only [Function.comp_apply, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), Pi.inv_apply,
    ln, abs_sub_comm (p n), ← one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hn

/-- A second term with absolute error tending to zero after division by rank.
This follows by averaging log p_i and transferring the result with theta. -/
theorem cipolla : Tendsto (fun n : ℕ => p n / n - log n - ll n) atTop (𝓝 (-1)) := by
  have hc := (logp.comp (tendsto_add_atTop_nat 1)).cesaro
  have h := ((hc.add mean_log).add mean_loglog).add theta_to_prime
  rw [zero_add,add_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [mean, ln, Function.comp_apply, sum_sub_distrib, theta_sum hn]
  ring

end SquareRatio
