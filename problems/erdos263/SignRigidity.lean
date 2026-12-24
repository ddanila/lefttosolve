import Curvature

/-! A one-sided tail of local defects forces decreasing ratios above one. -/
namespace SignRigidity263
open Filter Topology Seed263 ReducedSeries263 DefectLimit263 Curvature263 HankelOrbit263

lemma strictLimit {f : ℕ → ℝ} {a : ℝ} (t : Tendsto f atTop (𝓝 a))
    (h : ∀ᶠ i in atTop, f i < f (i+1)) : ∀ᶠ i in atTop, f i < a := by
  obtain ⟨n,l⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop n] with i hi
  refine (l i hi).trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds t ?_)
  filter_upwards [eventually_ge_atTop (i+1)] with j hj
  change f (i+1) ≤ f j
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (l j (by omega)).le

lemma decreasing {f : ℕ → ℝ} {a : ℝ} (t : Tendsto f atTop (𝓝 a))
    (h : ∀ᶠ i in atTop, f (i+1) < f i) : ∀ᶠ i in atTop, a < f i := by
  have v := strictLimit t.neg (h.mono fun i l => neg_lt_neg l)
  exact v.mono fun i l => neg_lt_neg_iff.mp l

lemma down {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (band : x ≤ 2*y)
    (neg : 2*y*((z-y)-(y-x)) - (y-x)^2 < 0) : (z-y)/y < (y-x)/x := by
  apply (div_lt_div_iff₀ hy hx).mpr
  have t := mul_lt_mul_of_pos_left neg hx
  have s := mul_le_mul_of_nonneg_right band (sq_nonneg (y-x))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*y by positivity)
  linarith only [t,s]

variable {b Y : ℕ → ℕ} {n : ℕ} (p : path b Y n)
include p

theorem support : ∀ᶠ i in atTop, 0 < rise Y i ∧ rise Y i ≤ 2*rise Y (i+1) ∧
    charge Y i ≠ 0 ∧ (0 < charge Y i ↔ 0 < F Y i) := by
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 2] with i hi a
  have h := (p (i+1)).1.2 i hi (by omega)
  have x := h.1
  have y := h.2.1
  have z := h.2.2.2.1
  have c := (p i).2.2.2 i hi (by omega)
  have e := (p (i+1)).2.2.2 (i+1) (by omega) (by omega)
  have q : 0 < (Y i:ℝ)^2*(Y (i+1):ℝ)^2 := by positivity
  have eq := identity Y i x y z
  refine ⟨by unfold rise; positivity,?_,?_,?_⟩
  · have u : rise Y i ≤ 9/8 := by
      unfold rise
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show Y (i+1)*8 ≤ 9*Y i by linarith [c.2.2])
    have l : 7/8 ≤ rise Y (i+1) := by
      unfold rise
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      exact_mod_cast (show 7*Y (i+1) ≤ Y (i+2)*8 by linarith [e.2.1])
    linarith
  · intro w
    rw [w,mul_zero] at eq
    exact nonzero p hi a (by exact_mod_cast eq)
  · rw [← Int.cast_pos (R := ℝ),eq,mul_pos_iff_of_pos_left q]

variable (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include hb lim

theorem recurrent : ∃ᶠ i in atTop, 0 < F Y i := by
  intro no
  have t := rises p hb lim
  have s : Tendsto (delta Y) atTop (𝓝 0) := by
    have w := (t.comp (tendsto_add_atTop_nat 1)).sub t
    norm_num at w
    exact w
  have q : Tendsto (fun i => delta Y i / rise Y i) atTop (𝓝 0) := by
    have w := s.div t (by norm_num : (1:ℝ) ≠ 0)
    norm_num at w
    exact w
  have d : ∀ᶠ i in atTop, delta Y (i+1)/rise Y (i+1) < delta Y i/rise Y i := by
    filter_upwards [support p,(tendsto_add_atTop_nat 1).eventually (support p),no] with i h k bad
    have neg := lt_of_le_of_ne (le_of_not_gt (mt h.2.2.2.mp bad)) h.2.2.1
    exact down h.1 k.1 h.2.1 neg
  have inc : ∀ᶠ i in atTop, rise Y i < rise Y (i+1) := by
    filter_upwards [decreasing q d,support p] with i l h
    exact sub_pos.mp ((div_pos_iff_of_pos_right h.1).mp l)
  obtain ⟨N,l⟩ := eventually_atTop.1 (strictLimit t inc)
  obtain ⟨i,hi,j⟩ := frequently_atTop.1 (jumps p hb lim 0) (max N n)
  have x := ((p (i+1)).1.2 i (by omega) (by omega)).1
  have e := l i (by omega)
  unfold rise at e
  unfold lift at j
  linarith [(div_lt_iff₀ (by positivity)).mp e]

theorem regular (pos : ∀ᶠ i in atTop, 0 < F Y i) :
    ∀ᶠ i in atTop, 1 < rise Y i ∧ rise Y (i+1) < rise Y i := by
  have t := rises p hb lim
  have s : Tendsto (delta Y) atTop (𝓝 0) := by
    have w := (t.comp (tendsto_add_atTop_nat 1)).sub t
    norm_num at w
    exact w
  have inc : ∀ᶠ i in atTop, delta Y i < delta Y (i+1) := by
    filter_upwards [support p,(tendsto_add_atTop_nat 1).eventually (support p),pos] with i h k good
    have e := h.2.2.2.mpr good
    unfold charge at e
    have a : 0 < rise Y (i+1) := k.1
    exact sub_pos.mp (pos_of_mul_pos_right ((sq_nonneg _).trans_lt (sub_pos.mp e))
      (show 0 ≤ 2*rise Y (i+1) by positivity))
  have dec : ∀ᶠ i in atTop, rise Y (i+1) < rise Y i :=
    (strictLimit s inc).mono fun _ l => sub_neg.mp l
  exact (decreasing t dec).and dec

#print axioms strictLimit
#print axioms decreasing
#print axioms down
#print axioms support
#print axioms recurrent
#print axioms regular
end SignRigidity263
