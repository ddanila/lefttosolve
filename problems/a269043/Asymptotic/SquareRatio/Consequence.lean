module

public import SquareRatio.LowerBound

@[expose] public section

open Filter Asymptotics Finset Reflected
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace SquareRatio

/-- Count actual square-index ratios falling strictly below four. -/
def dips (n h : ℕ) :=
  ((Ico n (n+h)).filter (fun k => ratio k < 4)).card

theorem deficits {d : ℝ} {n h : ℕ}
    (h0 : 0 < h) (hl : ∀ i ≥ n, 4-d ≤ ratio i) :
    (h : ℝ) * (4 - avg n h) ≤ (dips n h : ℝ) * d := by
  have h1 : (0:ℝ) < h := by positivity
  have e : (h:ℝ) * (4 - avg n h) = ∑ i ∈ Ico n (n+h), (4 - ratio i) := by
    simp only [avg,sum_sub_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
    field_simp
  rw [e]
  have v := sum_le_sum (s := Ico n (n+h)) (f := fun i => 4 - ratio i)
    (g := fun i => if ratio i < 4 then d else 0) fun i hi => by
      split_ifs with h
      · linarith [hl i (mem_Ico.mp hi).1]
      · linarith
  rw [← sum_filter, sum_const, nsmul_eq_mul] at v
  exact v

/-- For every a < 2/3, at least a h loglog(n)/log(n) different indices
in each admissible moving interval satisfy ratio i < 4. -/
theorem many : ∃ c : ℝ, 0 < c ∧
    ∀ a : ℝ, 0 < a → a < 2/3 → ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, wide c n h →
      a * h * log (log n) < dips n h * log n := by
  obtain ⟨c,hc,m⟩ := moving
  refine ⟨c,hc,fun a ha ha' => ?_⟩
  obtain ⟨d,hd,hd'⟩ := exists_between (show 3 < 2/a from (lt_div_iff₀ ha).mpr (by linarith))
  have dp : 0 < d := by linarith
  have q : 0 < 2 - d*a := sub_pos.mpr ((lt_div_iff₀ ha).mp hd')
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lower (4-d) (by linarith))
  filter_upwards [m 1 zero_lt_one, tll.eventually_gt_atTop ((constant+1)/(2-d*a)),
    eventually_ge_atTop N, eventually_gt_atTop 1] with n hn hn' hN' n1
  intro h hw
  have hp := hw.pos (by omega)
  have lh := Real.log_pos (show (1:ℝ) < n by exact_mod_cast n1)
  have low := deficits hp (fun i hi => (hN i (hN'.trans hi)).le)
  have hlim := (abs_lt.mp (hn h hw)).2
  have aux : d * a * ll n < (4 - avg n h) * log n := by
    dsimp [deviation] at hlim
    linarith [(div_lt_iff₀ q).mp hn']
  apply lt_of_mul_lt_mul_left _ dp.le
  calc
    _ = (h:ℝ) * (d*a*ll n) := by unfold ll; ring
    _ < h * ((4 - avg n h) * log n) :=
      mul_lt_mul_of_pos_left aux (by positivity)
    _ = h * (4 - avg n h) * log n := (mul_assoc _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right low lh.le).trans_eq (by ring)

/-- In particular, a strict undershoot occurs arbitrarily far out. -/
theorem dips_often : ∃ᶠ n in atTop, ratio n < 4 := by
  obtain ⟨c,hc,m⟩ := many
  have hsc := tn.eventually ((scale_increases hc).eventually_ge_atTop 1)
  have ev := (m (1/2) (by norm_num) (by norm_num)).and
    (hsc.and ((tll.eventually_gt_atTop 0).and (eventually_gt_atTop 1)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  rw [frequently_atTop]
  intro A
  let n := max A N
  obtain ⟨hd,hb,hl,h1⟩ := hN n (le_max_right _ _)
  have wide' : wide c n n := ⟨le_rfl, le_mul_of_one_le_right (Nat.cast_nonneg _) hb⟩
  have pd : 0 < dips n n := by
    by_contra! h
    have := hd n wide'
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at this
    unfold ll at hl
    have : 0 < 1 / 2 * (n:ℝ) * log (log n) := by positivity
    linarith
  obtain ⟨k,hk⟩ := card_pos.mp pd
  obtain ⟨a,b⟩ := mem_filter.mp hk
  exact ⟨k,(le_max_left _ _).trans (mem_Ico.mp a).1,b⟩

end SquareRatio
