module

public import SquareRatio.ThetaRatio

@[expose] public section

open Filter Asymptotics Finset Reflected
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace SquareRatio

def err (n : ℕ) := p (n^2) - theta (n^2)
def smooth (n : ℕ) := delta n / p n

theorem err_ratio (n : ℕ) :
    ratio n - smooth n = (err (n+1) - err n) * (p n)⁻¹ := by
  dsimp [ratio,smooth,delta,err]
  ring

/-- Abel summation as an inequality with one boundary term kept.
The coefficient w is nonnegative and decreasing. -/
theorem abel_bound (E w : ℕ → ℝ) (hw : Antitone w) (h0 : ∀ i, 0 ≤ w i)
    (a b : ℕ) (ab : a ≤ b) (M : ℝ)
    (bd : ∀ i : ℕ, a ≤ i → i ≤ b → |E i| ≤ M) :
    |(∑ k ∈ Ico a b, (E (k+1) - E k) * w k) - E b * w b| ≤
      M * (2 * w a - w b) := by
  induction b, ab using Nat.le_induction with
  | base =>
    simp only [Ico_self, sum_empty, zero_sub, abs_neg, abs_mul, abs_of_nonneg (h0 a)]
    rw [show 2*w a-w a=w a by ring]
    exact mul_le_mul_of_nonneg_right (bd _ le_rfl le_rfl) (h0 _)
  | succ b hb ih =>
    let S := ∑ k ∈ Ico a b, (E (k+1) - E k) * w k
    have d := sub_nonneg.mpr (hw (Nat.le_succ b))
    have ih' := ih (fun i l r => bd i l (Nat.le_succ_of_le r))
    rw [sum_Ico_succ_top hb]
    change |S + (E (b+1) - E b)*w b - E (b+1)*w (b+1)| ≤ _
    rw [show S + (E (b+1) - E b)*w b - E (b+1)*w (b+1) =
        (S - E b*w b) + E (b+1)*(w b - w (b+1)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg d]
    exact (add_le_add ih' (mul_le_mul_of_nonneg_right (bd _ (Nat.le_succ_of_le hb) le_rfl)
      d)).trans_eq (by ring)

/-- No assumption about individual gaps is needed for cancellation. -/
theorem cancel (a b : ℕ) (ab : a ≤ b) (M : ℝ)
    (bd : ∀ i : ℕ, a ≤ i → i ≤ b → |err i| ≤ M) :
    |∑ k ∈ Ico a b, (ratio k - smooth k)| ≤ 2 * M / p a := by
  have hw : Antitone (fun i => (p i)⁻¹) :=
    fun i j h => (inv_le_inv₀ (p_pos j) (p_pos i)).mpr (p_mono h)
  have h := abel_bound err _ hw (fun i => (inv_pos.mpr (p_pos i)).le) a b ab M bd
  have hp := inv_pos.mpr (p_pos b)
  have e := mul_le_mul_of_nonneg_right (bd b ab le_rfl) hp.le
  simp only [err_ratio]
  let S := ∑ k ∈ Ico a b, (err (k+1) - err k) * (p k)⁻¹
  change |S| ≤ _
  rw [← sub_add_cancel S (err b * (p b)⁻¹)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hp]
  exact (add_le_add h e).trans_eq (by ring)

theorem power_scale : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n ≤ i → i ≤ 2*n →
      |err i| * (scale c n)^2 * (log n)^2 ≤ (n:ℝ)^2 := by
  obtain ⟨b,hb,h⟩ := theta_estimate
  let c := b/4
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨K,hK⟩ := eventually_atTop.mp rank_uniform
  refine ⟨c,hc,?_⟩
  filter_upwards [tn.eventually_ge_atTop N, tn.eventually (scale_log (show 0 < 2*c by positivity) 128 3),
    eventually_ge_atTop K, eventually_ge_atTop 2] with n hn scale_large kn n2
  intro i ni im
  have h1 : (1:ℝ) < n := by exact_mod_cast n2
  have lp := Real.log_pos h1
  have km : n ≤ i^2 := ni.trans (Nat.le_self_pow (by decide) i)
  obtain ⟨_,u,l,_⟩ := hK (i^2) (kn.trans km) (i^2) (by omega) (by omega)
  have hn' : (n:ℝ) ≤ p (i^2) := (show (n:ℝ) ≤ (i^2 : ℕ) by exact_mod_cast km).trans l
  have ht := hN _ (hn.trans hn')
  have il : (i:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast im.trans (by nlinarith : 2*n ≤ n^2)
  have is : (i:ℝ) ≤ 2*n := by exact_mod_cast im
  have hz : log ((i:ℝ)^2) ≤ 4 * log n := by
    rw [Real.log_pow]
    have i0 : 0 < i := by omega
    have e := Real.log_le_log (show (0:ℝ) < i by positivity) il
    rw [Real.log_pow] at e
    norm_num at e ⊢
    linarith
  push_cast at u
  have w : p (i^2) ≤ 128 * (n:ℝ)^2 * log n := by
    refine u.trans ?_
    calc
      _ ≤ 8 * (2*(n:ℝ))^2 * (4 * log n) := by
        have := Real.log_nonneg (show (1:ℝ) ≤ (i:ℝ)^2 by
          exact_mod_cast (show 1 ≤ i^2 by omega))
        gcongr
      _ = _ := by ring
  have e : scale c n ^ 4 ≤ scale b (p (i^2)) := by
    rw [scale_four, show 4*c=b by unfold c; ring]
    exact scale_mono hb (by positivity) hn'
  have sl : 128 * log n ^ 3 ≤ scale c n ^ 2 := by rw [scale_sq]; exact scale_large
  apply le_of_mul_le_mul_right _ (show 0 < 128 * log n by positivity)
  have sn := scale_pos c n
  calc
    _ = |err i| * ((scale c n)^2 * (128 * log n ^ 3)) := by ring
    _ ≤ |err i| * ((scale c n)^2 * (scale c n)^2) := by gcongr
    _ = |err i| * (scale c n ^ 4) := by ring
    _ ≤ |err i| * scale b (p (i^2)) := mul_le_mul_of_nonneg_left e (abs_nonneg _)
    _ ≤ p (i^2) := by rw [err, abs_sub_comm]; exact ht
    _ ≤ _ := w.trans_eq (by ring)

/-- Admissible widths. They include a vanishing fraction of the starting index. -/
def wide (c : ℝ) (n h : ℕ) : Prop := h ≤ n ∧ (n:ℝ) ≤ h * scale c n

theorem wide.pos {n h : ℕ} {c : ℝ} (hw : wide c n h) (hn : 0 < n) : 0 < h := by
  by_contra! h0
  have a := hw.2
  rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_mul] at a
  exact (Nat.cast_pos.mpr hn : (0:ℝ) < n).not_ge a

theorem scaled_error : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ h, wide c n h →
      |∑ k ∈ Ico n (n+h), (ratio k - smooth k)| * log n ≤ 2 * h / log n := by
  obtain ⟨c,hc,he⟩ := power_scale
  refine ⟨c,hc,?_⟩
  filter_upwards [he, tn.eventually ((scale_increases hc).eventually_ge_atTop 1),
    rank_uniform, eventually_gt_atTop 1] with n he sc hpg hn
  intro h hw
  have hn' := (show (1:ℝ) < n by exact_mod_cast hn)
  have hl := Real.log_pos hn'
  have pp := p_pos n
  have ss := scale_pos c n
  let M := (n:ℝ)^2 / (scale c n ^ 2 * log n ^ 2)
  have hb : ∀ i : ℕ, n ≤ i → i ≤ n+h → |err i| ≤ M := by
    intro i hi hu
    have := hw.1
    dsimp [M]
    rw [le_div_iff₀ (by positivity)]
    rw [← mul_assoc]
    exact he i hi (by omega)
  apply (mul_le_mul_of_nonneg_right (cancel n (n+h) (by omega) M hb) hl.le).trans
  have pg := (hpg n (by omega) (by omega)).2.2.1
  have m : (n:ℝ)^2 ≤ h * scale c n ^ 2 * p n := by
    rw [pow_two]
    have b : (n:ℝ) ≤ h * scale c n ^ 2 := hw.2.trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ sc (by decide)) (Nat.cast_nonneg _))
    exact mul_le_mul b pg (by positivity) (by positivity)
  dsimp [M]
  field_simp
  nlinarith only [m]

end SquareRatio
