module

public import SquareRatio.PrimeExpansion

@[expose] public section

open Filter Asymptotics Finset Reflected
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace SquareRatio

/-- Square-rank increments of primes and of the corresponding theta sums. -/
def ratio (n : ℕ) := (p ((n+1)^2) - p (n^2)) / p n
def delta (n : ℕ) := theta ((n+1)^2) - theta (n^2)
def lead (n : ℕ) := 2 * log n + ll n

def constant : ℝ := 4 + 2 * log 2

theorem log_square : Tendsto (fun n : ℕ => log (p (n^2)) - lead n) atTop (𝓝 (log 2)) := by
  have sq : Tendsto (fun n : ℕ => n^2) atTop atTop := tendsto_pow_atTop (by decide)
  have ht := (logp.comp sq).add (tendsto_const_nhds (x := log 2))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  simp only [Function.comp_apply, ll, lead, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) h.ne']
  ring

theorem shift : Tendsto (fun n : ℕ => log (n+1 : ℝ) - log n) atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).add tn.inv_tendsto_atTop)
  rw [add_zero] at ht
  have h := ht.log one_ne_zero
  rw [Real.log_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  simp only [Pi.inv_apply]
  field_simp

theorem upper_log : Tendsto (fun n : ℕ => log (p ((n+1)^2)) - lead n) atTop (𝓝 (log 2)) := by
  have h := ((shift.div_atTop tl).add (tendsto_const_nhds (x := (1:ℝ))))
  rw [zero_add] at h
  have h' := h.log one_ne_zero
  rw [Real.log_one] at h'
  have hl : Tendsto (fun n => ll (n+1) - ll n) atTop (𝓝 0) := by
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
  have ht := (log_square.comp (tendsto_add_atTop_nat 1)).add ((shift.const_mul 2).add hl)
  rw [mul_zero,add_zero,add_zero] at ht
  apply ht.congr
  intro n
  simp only [Function.comp_apply, lead, Nat.cast_add, Nat.cast_one]
  ring

theorem bracket {n : ℕ} (hn : 0 < n) :
    (2*(n:ℝ)+1) * log (p (n^2)) ≤ delta n ∧
    delta n ≤ (2*(n:ℝ)+1) * log (p ((n+1)^2)) := by
  have ij : n^2 ≤ (n+1)^2 := by gcongr; omega
  rw [delta, theta_inc (by positivity) ij]
  have term : ∀ t ∈ Ico (n^2) ((n+1)^2),
      log (p (n^2)) ≤ log (p (t+1)) ∧ log (p (t+1)) ≤ log (p ((n+1)^2)) := by
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Ico.mp ht
    exact ⟨Real.log_le_log (p_pos _) (p_mono (by omega)), Real.log_le_log (p_pos _) (p_mono hu)⟩
  have lo := sum_le_sum (s := Ico (n^2) ((n+1)^2)) fun t ht => (term t ht).1
  have hi := sum_le_sum (s := Ico (n^2) ((n+1)^2)) fun t ht => (term t ht).2
  have sz : (↑((n+1)^2 - n^2 : ℕ) : ℝ) = 2 * (n:ℝ)+1 := by
    rw [Nat.cast_sub ij]
    push_cast
    ring
  simpa only [sum_const, nsmul_eq_mul, Nat.card_Ico, sz] using And.intro lo hi

theorem theta_per_rank :
    Tendsto (fun n : ℕ => delta n / (2*(n:ℝ)+1) - lead n) atTop (𝓝 (log 2)) := by
  refine log_square.squeeze' upper_log ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn
  · gcongr
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (bracket hn).1
  · gcongr
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (bracket hn).2

theorem delta_first : Tendsto (fun n : ℕ =>
    delta n / n - 4 * log n - 2 * ll n) atTop (𝓝 (2*log 2)) := by
  let v (n : ℕ) := delta n / (2*(n:ℝ)+1) - lead n
  have h : Tendsto v atTop (𝓝 (log 2)) := theta_per_rank
  have g : Tendsto (fun n : ℕ => ll n / n) atTop (𝓝 0) := by
    have hg := lldiv.mul ldiv
    rw [mul_zero] at hg
    apply hg.congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    have h' := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    dsimp [ll]
    field_simp
  have ht := (h.const_mul 2).add (((h.div_atTop tn).add (ldiv.const_mul 2)).add g)
  rw [mul_zero,add_zero,add_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp [v,lead]
  field_simp
  ring

theorem ll2 : Tendsto (fun n : ℕ => (ll n)^2 / log n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  simpa only [Real.rpow_two,Real.rpow_one, Function.comp_def, ln, ll] using h.comp tl

theorem weighted : Tendsto (fun n : ℕ =>
    delta n / n - 4 * (p n / n) + 2 * ll n) atTop (𝓝 constant) := by
  have h := delta_first.sub (cipolla.const_mul 4)
  rw [show 2 * log 2 - 4 * -1 = constant by unfold constant; ring] at h
  apply h.congr
  intro n
  ring

theorem theta_second : Tendsto (fun n : ℕ =>
    log n * (delta n / p n - 4) + 2 * ll n) atTop (𝓝 constant) := by
  have h := ((weighted.add (((lldiv.mul cipolla).add ll2).const_mul 2)).div pnt one_ne_zero)
  rw [zero_mul,zero_add,mul_zero,add_zero,div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h1 := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have h2 := p_pos n
  dsimp [ll]
  field_simp
  ring

end SquareRatio
