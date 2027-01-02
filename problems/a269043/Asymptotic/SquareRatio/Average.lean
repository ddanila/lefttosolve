module

public import SquareRatio.Partial

@[expose] public section

open Filter Asymptotics Finset Reflected
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace SquareRatio

def avg (n h : ℕ) := (∑ i ∈ Ico n (n+h), ratio i) / h

def deviation (n : ℕ) (u : ℝ) := log n * (u - 4) + 2 * ll n

theorem smooth_lim : Tendsto (fun n => smooth n - 4) atTop (𝓝 0) := by
  have t := (theta_second.div_atTop tl).sub (lldiv.const_mul 2)
  rw [mul_zero, sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  dsimp [smooth, ll, ln]
  field_simp
  ring

/-- Move the two normalizing logarithms from any index k in [n,2n] to n. -/
theorem oscillation {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k → k ≤ 2*n →
      |deviation n (smooth k) - constant| ≤ e := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp theta_second (e/4) (by positivity))
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp smooth_lim (e/4) (by positivity))
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop B, eventually_gt_atTop 1,
    tl.eventually_ge_atTop ((e/4)⁻¹)] with n a b hn ht
  intro k nk kn
  have h1 := hA k (a.trans nk)
  have h2 := hB k (b.trans nk)
  rw [Real.dist_eq] at h1 h2
  rw [sub_zero] at h2
  have g : 0 < (n : ℝ) := by positivity
  have g' : 0 < (k : ℝ) := g.trans_le (by exact_mod_cast nk)
  have d : log k - log n ≤ 1 := by
    have := Real.log_le_log g' (show (k:ℝ) ≤ 2*n by exact_mod_cast kn)
    rw [Real.log_mul (by norm_num) g.ne'] at this
    linarith [Real.log_two_lt_d9]
  have z := Real.log_le_log g (show (n:ℝ) ≤ k by exact_mod_cast nk)
  have la := (loglog_step hn nk (show 0 < e/4 by positivity) ht).trans
    (by simpa using mul_le_mul_of_nonneg_left d (show 0 ≤ e/4 by positivity) : e/4 * _ ≤ e/4)
  have gap : |(log n - log k) * (smooth k - 4)| ≤ e/4 := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr z)]
    exact (mul_le_mul d h2.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ha : |deviation k (smooth k) - constant| ≤ e/4 := h1.le
  unfold deviation at ha ⊢
  rw [abs_le] at gap la ha ⊢
  constructor <;> linarith

theorem smoothed_mean {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 0 < h → h ≤ n →
      |deviation n ((∑ k ∈ Ico n (n+h), smooth k) / h) - constant| ≤ e := by
  filter_upwards [oscillation he] with n ho
  intro h hh hn
  have hp : (0 : ℝ) < h := by positivity
  have E : deviation n ((∑ k ∈ Ico n (n+h), smooth k) / h) - constant =
      (∑ k ∈ Ico n (n+h), (deviation n (smooth k) - constant)) / h := by
    simp only [deviation, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
      Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
    field_simp
  rw [E, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ ∑ k ∈ Ico n (n+h), |deviation n (smooth k) - constant| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Ico n (n+h), e := sum_le_sum fun k hk =>
      ho k (mem_Ico.mp hk).1 (by have := (mem_Ico.mp hk).2; omega)
    _ = _ := by rw [sum_const,Nat.card_Ico, Nat.add_sub_cancel_left,nsmul_eq_mul,mul_comm]

/-- The uniform, second-order local mean. -/
theorem moving : ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, wide c n h →
      |deviation n (avg n h) - constant| < ε := by
  obtain ⟨c,hc,he⟩ := scaled_error
  refine ⟨c,hc,fun ε hp => ?_⟩
  have lim := (tendsto_const_nhds (x := (2:ℝ))).div_atTop tl
  filter_upwards [he, smoothed_mean (half_pos hp), eventually_gt_atTop 1,
    lim.eventually_lt_const (half_pos hp)] with n err' hm hn hs
  intro h hw
  have h0 := hw.pos (by omega)
  have h' : (0:ℝ) < h := by positivity
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have u := hm h h0 hw.1
  let m := (∑ k ∈ Ico n (n+h), smooth k) / h
  have v : |deviation n (avg n h) - deviation n m| < ε/2 := by
    have E : deviation n (avg n h) - deviation n m =
        (∑ k ∈ Ico n (n+h), (ratio k - smooth k)) * log n / h := by
      rw [sum_sub_distrib]
      dsimp [deviation,avg,m]
      ring
    rw [E,abs_div,abs_of_pos h',abs_mul,abs_of_pos hl]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (err' h hw) h'.le) ?_
    rw [show (2 * h / log n) / (h:ℝ) = 2 / log n by field_simp]
    exact hs
  have t := abs_sub_le (deviation n (avg n h)) (deviation n m) constant
  exact lt_of_le_of_lt t ((add_lt_add_of_lt_of_le v u).trans_eq (add_halves ε))

/-- Any eligible width gives precisely the same limit and approaches from below. -/
theorem asymptotic : ∃ c : ℝ, 0 < c ∧
    ∀ H : ℕ → ℕ, (∀ᶠ n in atTop, wide c n (H n)) →
    Tendsto (fun n : ℕ => log n * (avg n (H n) - 4) + 2 * log (log n))
      atTop (𝓝 (4 + 2 * log 2)) ∧
    Tendsto (fun n => avg n (H n)) atTop (𝓝 4) ∧
    ∀ᶠ n in atTop, avg n (H n) < 4 := by
  obtain ⟨c,hc,m⟩ := moving
  refine ⟨c,hc,fun H hw => ?_⟩
  have t : Tendsto (fun n => deviation n (avg n (H n))) atTop (𝓝 constant) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [m ε hε,hw] with n hn h
    rw [Real.dist_eq]
    exact hn _ h
  refine ⟨t,?_,?_⟩
  · have u := ((t.div_atTop tl).sub (lldiv.const_mul 2)).add
      (tendsto_const_nhds (x := (4:ℝ)))
    rw [mul_zero,sub_zero,zero_add] at u
    apply u.congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    dsimp [deviation, ll, ln]
    field_simp
    ring
  · filter_upwards [t.eventually_lt_const (show constant < constant + 1 by linarith),
      tll.eventually_gt_atTop ((constant+1)/2), eventually_gt_atTop 1] with n hn hn' h1
    have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast h1)
    dsimp [deviation] at hn
    by_contra! h
    linarith [mul_nonneg hl.le (sub_nonneg.mpr h)]

end SquareRatio
