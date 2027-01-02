import OMAReductions.R_oeis_a161847_R1_H1_R1

-- Step oeis-a161847.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a161847.R1.H1.R1
-- Credit: @ddanila
-- H2 := Tendsto (fun n : ℕ => Real.sqrt (prime (n^2) + 4 * prime n : ℕ) / prime n)     atTop (𝓝 0)

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1f3ea62e64aadb0e2d795dc2b8343ae032304bbf/reductions/oeis-a161846.R2.lean#L15-L70
-- The first four lemmas are the one-based Chebyshev estimates from A161846.
-- We use them in both directions to identify the scale of the whole window.

namespace SquareWindow
open OMA.S_oeis_a161847 Filter Topology Real

lemma index_bound (n : ℕ) : (n : ℝ) + 1 ≤ prime n := by
  have := Nat.add_two_le_nth_prime (n-1)
  unfold prime
  exact_mod_cast (show n + 1 ≤ Nat.nth Nat.Prime (n-1) by omega)

lemma pmono : Monotone prime := by
  intro a b hab
  exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (Nat.sub_le_sub_right hab 1)

lemma count_index {n : ℕ} (hn : 1 ≤ n) : Nat.primeCounting (prime n) = n := by
  have h : Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1) + 1) = n-1+1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime _
  exact h.trans (Nat.sub_add_cancel hn)

/-- Coarse constants only. For the upper bound, use the tangent estimate
for log at 8n to absorb the term involving the unknown prime. -/
lemma coarse : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) * log n ≤ 5 * prime n ∧ (prime n : ℝ) ≤ 16 * (n * log n) := by
  have ht : Tendsto (fun n : ℕ => (prime n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [index_bound n] : ∀ n : ℕ, (n : ℝ) ≤ prime n)
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 8,
    ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))] with n hn h
  have hc := count_index (show 1 ≤ n by omega)
  rw [Nat.floor_natCast, hc] at h
  have hx : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hi := index_bound n
  have hp : 1 < (prime n : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog := log_pos hp
  constructor
  · have h₁ := (le_div_iff₀ hlog).mp h
    have h₂ := mul_le_mul_of_nonneg_left (log_le_log hn0 (by linarith : (n : ℝ) ≤ prime n))
      hn0.le
    nlinarith [mul_le_mul_of_nonneg_right (log_le_self (show (0:ℝ) ≤ 4 by norm_num))
      (show (0:ℝ) ≤ prime n by positivity)]
  · have hg := Chebyshev.pi_ge (prime n)
    rw [hc, div_le_iff₀ hlog] at hg
    have hplus : log ((prime n : ℝ) + 1) ≤ 2 * log (prime n) := by
      have hl := log_le_log (by positivity : 0 < (prime n : ℝ) + 1)
        (show (prime n : ℝ) + 1 ≤ (prime n : ℝ)^2 by nlinarith)
      simpa [log_pow] using hl
    have hfirst : (prime n : ℝ) / 2 ≤ 2 * n * log (prime n) := by
      nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
        (show 0 ≤ (prime n : ℝ) by positivity)]
    have htan := log_le_self (show 0 ≤ (prime n : ℝ) / (8 * n) by positivity)
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hn0.ne',
      le_div_iff₀ (by positivity)] at htan
    nlinarith [mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ) < 8) hx) hn0.le]

/-- Two-sided bounds for the squared ratio after multiplying by log n.
The same estimates work simultaneously for all real points in the window. -/
theorem scale : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
    prime (n^2) ≤ x → x ≤ (prime (n^2) : ℝ) + 4 * prime n →
    (prime n : ℝ)^2 ≤ 640 * (x * log n) ∧ x * log n ≤ 4000 * (prime n : ℝ)^2 := by
  have sq : Tendsto (fun n : ℕ => n^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [coarse, sq.eventually coarse, eventually_gt_atTop 1] with n hn hs h1
  intro x hx hy
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast h1)
  have hpn := pmono (show n ≤ n^2 from Nat.le_self_pow (by decide) n)
  have hp : (prime n : ℝ) ≤ prime (n^2) := by exact_mod_cast hpn
  push_cast at hs
  rw [log_pow] at hs
  norm_num at hs
  have lo : (n : ℝ)^2 * (2 * log n) ≤ 5 * x := hs.1.trans (by linarith)
  have hi : x ≤ 80 * ((n : ℝ)^2 * (2 * log n)) := by linarith [hs.2]
  constructor
  · have a := pow_le_pow_left₀ (by positivity) hn.2 2
    linarith only [a, mul_le_mul_of_nonneg_right lo hl.le]
  · have a := pow_le_pow_left₀ (by positivity) hn.1 2
    linarith only [a, mul_le_mul_of_nonneg_right hi hl.le]

/-- Every choice of an intermediate endpoint has negligible square root. -/
theorem uniform (x : ℕ → ℝ)
    (hx : ∀ᶠ n : ℕ in atTop, (prime (n^2) : ℝ) ≤ x n ∧
        x n ≤ (prime (n^2) : ℝ) + 4 * prime n) :
    Tendsto (fun n => √(x n) / prime n) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (4000 : ℝ))).div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht : Tendsto (fun n : ℕ => √(4000 / log n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sqrt_zero] using h.sqrt
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ ht
  filter_upwards [hx, scale, eventually_gt_atTop 1] with n hx hs hn
  have hl := log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have hp : 0 < (prime n : ℝ) := by linarith [index_bound n, Nat.cast_nonneg (α := ℝ) n]
  have hi := (hs _ hx.1 hx.2).2
  rw [div_le_iff₀ hp]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (by positivity)]
  rwa [div_mul_eq_mul_div, le_div_iff₀ hl]

end SquareWindow

open OMA.S_oeis_a161847 in
theorem OMA.solution : OMA.R_oeis_a161847_R1_H1_R1.H2 := by
  refine SquareWindow.uniform (fun n => ((prime (n^2) + 4 * prime n : ℕ) : ℝ)) ?_
  exact Filter.Eventually.of_forall fun n => by push_cast; constructor <;> first | rfl | positivity | linarith
