module

public import SquareRatio.Consequence

@[expose] public section

open Filter Asymptotics Finset Reflected
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace SquareRatio

/-- The expected deficit below four, up to o(1/log n). -/
def f (n : ℕ) := (2 * ll n - constant) / log n

theorem f_zero : Tendsto f atTop (𝓝 0) := by
  have h := (lldiv.const_mul 2).sub ((tendsto_const_nhds (x := constant)).div_atTop tl)
  rw [mul_zero,sub_zero] at h
  apply h.congr
  intro n
  dsimp [ll,ln,f]
  ring

theorem slow {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k → k ≤ 2*n →
      |f k - f n| * log k ≤ e ∧ log k ≤ (9/8) * log n := by
  filter_upwards [tl.eventually_ge_atTop ((e/4)⁻¹), tl.eventually_ge_atTop 8,
    eventually_gt_atTop 1, Metric.tendsto_nhds.mp f_zero _ (half_pos he)] with n te t8 n1 hf
  intro k nk kn
  have nl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast n1)
  have g : 0 < (n : ℝ) := by positivity
  have g' : 0 < (k : ℝ) := g.trans_le (by exact_mod_cast nk)
  have d : log k - log n ≤ 1 := by
    have := Real.log_le_log g' (show (k:ℝ) ≤ 2*n by exact_mod_cast kn)
    rw [Real.log_mul (by norm_num) g.ne'] at this
    linarith [Real.log_two_lt_d9]
  have z := Real.log_le_log g (show (n:ℝ) ≤ k by exact_mod_cast nk)
  have kl := nl.trans_le z
  have la := (loglog_step n1 nk (show 0 < e/4 by positivity) te).trans
    (by simpa using mul_le_mul_of_nonneg_left d (show 0 ≤ e/4 by positivity) : e/4 * _ ≤ e/4)
  change 8 ≤ log n at t8
  refine ⟨?_, by linarith⟩
  have E : (f k - f n) * log k = 2 * (ll k - ll n) + f n * (log n - log k) := by
    unfold f
    field_simp
    ring
  rw [Real.dist_eq, sub_zero] at hf
  rw [← abs_of_pos kl, ← abs_mul, E]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_sub_comm (log n), abs_of_nonneg (sub_nonneg.mpr z),
    abs_sub_comm (ll k), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_left d (abs_nonneg (f n))]

def remainder (n : ℕ) := (∑ k ∈ range n, (ratio k - 4)) + n * f n

/-- Cut a prefix at the upper half of its length. -/
theorem half_error {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h ≤ n → n ≤ 2*h →
      |remainder (n+h) - remainder n| * log (n+h : ℕ) ≤
        (e/4) * (↑(n+h) : ℝ) := by
  obtain ⟨c,hc,m⟩ := moving
  have ss := tn.eventually ((scale_increases hc).eventually_ge_atTop 2)
  have ep : 0 < e/16 := by positivity
  filter_upwards [m _ ep, slow ep, ss, eventually_gt_atTop 1] with n a b s hn
  intro h lo hi
  have hw : wide c n h := ⟨lo, by
    have hl := (show (n:ℝ) ≤ 2*h by exact_mod_cast hi)
    exact hl.trans (by rw [mul_comm]; gcongr)⟩
  have w := a h hw
  have hp := hw.pos (by omega)
  have h0 : (0:ℝ) < h := by positivity
  have ln' := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have l' := Real.log_pos (show (1:ℝ) < (↑(n+h):ℝ) by exact_mod_cast (show 1<n+h by omega))
  obtain ⟨u,v⟩ := b (n+h) (by omega) (by omega)
  let m := avg n h - 4 + f n
  have mw : |m| * log n < e/16 := by
    rw [← abs_of_pos ln', ← abs_mul, show m * log n =
        deviation n (avg n h) - constant by dsimp [m,f,deviation]; field_simp; ring]
    exact w
  have E : remainder (n+h) - remainder n =
      (h:ℝ) * m + (↑(n+h):ℝ) * (f (n+h) - f n) := by
    unfold remainder
    rw [← sum_range_add_sum_Ico _ (show n ≤ n+h by omega)]
    dsimp [m,avg]
    rw [sum_sub_distrib (f := ratio) (s := Ico n (n+h)), sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul, Nat.cast_add]
    field_simp
    ring
  rw [E]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) l'.le).trans
  rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (n+h))]
  have z : |m| * log (↑(n+h) : ℝ) ≤ 2 * (e/16) := by
    linarith [mul_le_mul_of_nonneg_left v (abs_nonneg m)]
  have l : (h:ℝ) ≤ (↑(n+h) : ℝ) := by push_cast; linarith
  linarith only [mul_le_mul_of_nonneg_left z h0.le,
    mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) (n+h)),
    mul_le_mul_of_nonneg_right l ep.le, mul_nonneg h0.le ep.le]

/-- No hypothesis on the first finitely many indices is required. -/
theorem prefix_bound {e : ℝ} (he : 0 < e) :
    ∃ B : ℝ, ∀ n : ℕ, |remainder n| ≤ B + e * n / log n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((half_error he).and ((slow he).and (eventually_gt_atTop 1)))
  let I := range (2*N+4)
  obtain ⟨B,hB⟩ := (I.image fun n => |remainder n| - e * n / log n).exists_le
  refine ⟨B,fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < 2*N+4
    · have r := hB _ (mem_image_of_mem (fun n => |remainder n| - e * n / log n)
        (show k ∈ I from mem_range.mpr h))
      exact sub_le_iff_le_add.mp r
    let n := (k+1)/2
    let w := k/2
    have ns : n + w = k := by unfold n w; omega
    have wn : w ≤ n := by unfold n w; omega
    have nw : n ≤ 2*w := by unfold n w; omega
    have nk : n < k := by unfold n; omega
    obtain ⟨a,b,c⟩ := hN n (by unfold n; omega)
    have nl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast c)
    have kl := Real.log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
    have z := (b k nk.le (by omega)).2
    have v := a w wn nw
    rw [ns] at v
    have gap : |remainder k - remainder n| ≤ e/4 * k / log k := (le_div_iff₀ kl).mpr v
    have rr : 3 * (n:ℝ) ≤ 2 * k := by exact_mod_cast (show 3*n ≤ 2*k by omega)
    have cg : e * n / log n ≤ (3*e/4) * k / log k := by
      rw [div_le_div_iff₀ nl kl]
      exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ e * n)).trans
        (by linarith only [mul_le_mul_of_nonneg_left rr (mul_pos he nl).le])
    have ih' := ih n nk
    calc
      _ ≤ |remainder k - remainder n| + |remainder n| := by
        simpa using abs_add_le (remainder k - remainder n) (remainder n)
      _ ≤ e/4 * k / log k + (B + (3*e/4) * k / log k) :=
        add_le_add gap (ih'.trans (by gcongr))
      _ = _ := by ring

/-- Average indexed from zero temporarily, to use half-open sums. -/
def firstMean (n : ℕ) := (∑ k ∈ range n, ratio k) / n

theorem prefix_limit :
    Tendsto (fun n => deviation n (firstMean n)) atTop (𝓝 constant) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨B,hB⟩ := prefix_bound (half_pos he)
  have ht := ldiv.const_mul B
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (half_pos he), eventually_gt_atTop 1] with n hn hn1
  have nl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn1)
  have np : (0:ℝ) < n := by positivity
  have eq : deviation n (firstMean n) - constant = remainder n * (log n / n) := by
    dsimp [deviation,firstMean,remainder,f]
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
    ring
  rw [Real.dist_eq,eq,abs_mul,abs_of_pos (div_pos nl np)]
  calc
    _ ≤ (B + ε/2 * n / log n) * (log n / n) :=
      mul_le_mul_of_nonneg_right (hB n) (by positivity)
    _ = B * (log n / n) + ε/2 := by field_simp
    _ < ε := by linarith

theorem prefix_four : Tendsto firstMean atTop (𝓝 4) := by
  have h := ((prefix_limit.div_atTop tl).sub (lldiv.const_mul 2)).add
    (tendsto_const_nhds (x := (4:ℝ)))
  rw [mul_zero,sub_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have nl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  dsimp [deviation,ll,ln]
  field_simp
  ring

/-- The arithmetic mean of the actual ratios from i = 1 to i = n, inclusive. -/
theorem cesaro :
    Tendsto (fun n : ℕ => log n * (mean ratio n - 4) + 2 * log (log n))
      atTop (𝓝 (4 + 2 * log 2)) ∧
    Tendsto (mean ratio) atTop (𝓝 4) ∧
    (∀ᶠ n in atTop, mean ratio n < 4) := by
  have pf := prefix_four.comp (tendsto_add_atTop_nat 1)
  have ds : Tendsto (fun n => ll (n+1) - ll n) atTop (𝓝 0) := by
    have h := (shift.div_atTop tl).add (tendsto_const_nhds (x := (1:ℝ)))
    rw [zero_add] at h
    have h' := h.log one_ne_zero
    rw [Real.log_one] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    have ng := (show (1:ℝ) < n by exact_mod_cast hn)
    have h1 := Real.log_pos ng
    have h2 := Real.log_pos (show 1 < (n : ℝ)+1 by linarith)
    simp only [ll, ln, Nat.cast_add, Nat.cast_one]
    rw [← Real.log_div h2.ne' h1.ne']
    congr 1
    field_simp
    ring
  have ag : ∀ n : ℕ, 0 < n →
      mean ratio n = firstMean (n+1) + (firstMean (n+1) - ratio 0) / n := by
    intro n hn
    dsimp [mean,firstMean]
    rw [sum_range_succ', Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  have m : Tendsto (mean ratio) atTop (𝓝 4) := by
    have t := pf.add ((pf.sub (tendsto_const_nhds (x := ratio 0))).div_atTop tn)
    rw [add_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (ag n hn).symm
  have d : Tendsto (fun n => deviation n (mean ratio n)) atTop (𝓝 constant) := by
    have g := (((prefix_limit.comp (tendsto_add_atTop_nat 1)).sub
      (shift.mul (pf.sub (tendsto_const_nhds (x := (4:ℝ)))))).sub (ds.const_mul 2)).add
        (ldiv.mul (pf.sub (tendsto_const_nhds (x := ratio 0))))
    rw [zero_mul,sub_zero,mul_zero,sub_zero,zero_mul,add_zero] at g
    apply g.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [deviation,ag n hn,Function.comp_apply,Nat.cast_add,Nat.cast_one]
    ring
  refine ⟨d,m,?_⟩
  filter_upwards [d.eventually_lt_const (show constant < constant + 1 by linarith),
    tll.eventually_gt_atTop ((constant+1)/2), eventually_gt_atTop 1] with n hn hn' h1
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast h1)
  dsimp [deviation] at hn
  by_contra! h
  linarith [mul_nonneg hl.le (sub_nonneg.mpr h)]

end SquareRatio
