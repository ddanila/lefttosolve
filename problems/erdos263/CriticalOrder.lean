import MovingOrder

/-! A uniform expansion past the first change of sign. -/
namespace CriticalOrder263
open Filter Topology ReducedSeries263 Seed263 Orbit263 OriginSignal263 MovingOrder263

theorem second {R : ℕ → ℝ} (pos : ∀ i, 0 < R i) (i r : ℕ)
    (down : ∀ j ≥ i+1, R (j+1) ≤ R j ∧ 2*(r:ℝ)*R (j+1) ≤ R j)
    (ls : List ℕ) (lags : ∀ l ∈ ls, 0 < l) (len : ls.length ≤ r) :
    |mixed R ls i - (R i - (ls.count 1:ℝ)*R (i+1))| ≤
      (ls.length:ℝ)^2 * R (i+2) := by
  induction ls with
  | nil => simp [mixed]
  | cons l ls ih =>
    have lp := lags l (by simp)
    have h : ∀ x ∈ ls, 0 < x := fun x hx => lags x (by simp [hx])
    have m : ls.length ≤ r := by simp at len; omega
    have e := abs_le.mp (ih h m)
    have y := envelope pos (i+1) r down ls h m (i+l) (by omega)
    have w := mul_nonneg (Nat.cast_nonneg (α := ℝ) ls.length) (pos (i+2)).le
    rw [mixed, List.length_cons, List.count_cons]
    split
    · have eq : l = 1 := by simpa using ‹(l == 1) = true›
      subst l
      push_cast
      apply abs_le.mpr
      constructor <;> nlinarith [e.1,e.2,y.1,y.2.1,pos (i+2)]
    · have ne : l ≠ 1 := by simpa using ‹¬ (l == 1) = true›
      have t (j : ℕ) (hj : i+2 ≤ j) : R j ≤ R (i+2) := by
        induction j,hj using Nat.le_induction with
        | base => exact le_rfl
        | succ j hj ht => exact ((down j (by omega)).1).trans ht
      push_cast
      apply abs_le.mpr
      constructor <;> nlinarith [e.1,e.2,y.2.1,y.2.2,t (i+l) (by omega),pos (i+l),pos (i+2)]

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o hb lim

theorem expansion : ∀ᶠ i in atTop, ∀ ls : List ℕ, (∀ l ∈ ls, 0 < l) →
    8*(ls.length:ℝ) ≤ A (i+1) →
    |mixed R ls i - (R i - (ls.count 1:ℝ)*R (i+1))| ≤
      (ls.length:ℝ)^2 * R (i+2) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((fast o hb lim).and (OriginFloor263.shrink o hb lim))
  filter_upwards [eventually_ge_atTop m] with i mi
  intro ls lags len
  apply second o.rp i ls.length _ ls lags le_rfl
  intro j hj
  have t := hm j (by omega)
  have s := t.2
  rw [← OriginFloor263.remainder o hb lim,← OriginFloor263.remainder o hb lim] at s
  have mono : A (i+1) ≤ A j := by
    unfold A
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  exact ⟨by linarith [o.rp (j+1)],by
    linarith [t.1,mul_le_mul_of_nonneg_right (len.trans mono) (o.rp (j+1)).le]⟩

theorem ratio : Tendsto (fun i => A i * R (i+1) / R i) atTop (𝓝 1) := by
  have inv : Tendsto (fun i => (b i:ℝ)/A i) atTop (𝓝 1) := by
    simpa [Pi.inv_def,inv_div] using lim.inv₀ one_ne_zero
  have t := ((OriginPath263.ratioLimit o hb lim).comp (tendsto_add_atTop_nat 1)).mul
    (inv.mul (lim.comp (tendsto_add_atTop_nat 1)))
  norm_num at t
  apply t.congr'
  filter_upwards with i
  simp only [OriginFloor263.remainder o hb lim,OriginFloor263.tailError,square]
  have := ap i
  have h := hb i
  have j := hb (i+1)
  have x := OriginPath263.pos o hb (i+1)
  field_simp

#print axioms second
#print axioms expansion
#print axioms ratio

omit o hb lim in
theorem large : Tendsto A atTop atTop := by
  unfold A
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))

variable {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) {L : ℕ → List ℕ}
    (lags : ∀ n, ∀ l ∈ L n, 0 < l) {c d : ℝ}
    (size : Tendsto (fun n => ((L n).length:ℝ)/A (f n)) atTop (𝓝 c))
    (ones : Tendsto (fun n => ((L n).count 1:ℝ)/A (f n)) atTop (𝓝 d))

include hf lags size ones in
theorem transition :
    Tendsto (fun n => mixed R (L n) (f n) / R (f n)) atTop (𝓝 (1-d)) := by
  have inv := (large.comp hf).inv_tendsto_atTop
  have sm := (size.mul inv).const_mul 8
  simp only [mul_zero] at sm
  have ok : ∀ᶠ n in atTop, 8*((L n).length:ℝ) ≤ A (f n+1) := by
    filter_upwards [sm.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n h
    rw [square]
    simp only [Pi.inv_apply, Function.comp_apply] at h
    have := ap (f n)
    field_simp at h
    nlinarith
  have y := (ratio o hb lim).comp hf
  have w := (ratio o hb lim).comp ((tendsto_add_atTop_nat 1).comp hf)
  have bd := ((((size.pow 2).mul y).mul w).mul inv)
  simp only [mul_zero] at bd
  have z := (tendsto_const_nhds (x := (1:ℝ))).sub (ones.mul y)
  rw [mul_one] at z
  have lo := z.sub bd
  have hi := z.add bd
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [ok,hf.eventually (expansion o hb lim)] with n len h
    have t := abs_le.mp (h (L n) (lags n) len)
    have a := ap (f n)
    have b1 := o.rp (f n)
    have b2 := o.rp (f n+1)
    simp only [Pi.inv_apply,Function.comp_apply,square]
    field_simp
    linarith [t.1,t.2]

theorem scale : Tendsto (fun i => (q:ℝ)*(scaledPrefix b (i+1)/b i)/R i) atTop (𝓝 1) := by
  have z : Tendsto (fun i => R i / X i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds o.zero
    · exact fun i => div_nonneg (o.rp i).le (by positivity)
    · intro i
      have u : (1:ℝ) ≤ (X i:ℝ) := by exact_mod_cast (show 1 ≤ X i from OriginPath263.pos o hb i)
      exact div_le_self (o.rp i).le u
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub (z.comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards with i
  simp only [Function.comp_apply,OriginFloor263.remainder o hb lim i,OriginFloor263.tailError]
  have := hb i
  have x := OriginPath263.pos o hb (i+1)
  field_simp
  linarith [o.approx (i+1)]

#print axioms large
#print axioms transition
#print axioms scale

omit o hb lim in
theorem gap {z : ℤ} {g : ℕ} (dv : (g:ℤ) ∣ z) (ne : z ≠ 0) :
    (g:ℝ) ≤ |(z:ℝ)| := by
  exact_mod_cast (Int.le_of_dvd (abs_pos.mpr ne) (show (g:ℤ) ∣ |z| by
    rcases le_total 0 z with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,dvd_neg]))

include hf lags size ones in
theorem forced (small : Tendsto (fun n =>
    mixed (scaledPrefix b) (L n) (f n) / repetition b (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => mixed (scaledPrefix b) (L n) (f n) /
      (scaledPrefix b (f n+1)/b (f n))) atTop (𝓝 (d-1)) := by
  have t := transition o hb lim hf lags size ones
  have u := t.mul (o.zero.comp hf)
  rw [mul_zero] at u
  have vanish : Tendsto (fun n => mixed R (L n) (f n)) atTop (𝓝 0) := by
    apply u.congr'
    filter_upwards with n
    exact div_mul_cancel₀ _ (o.rp _).ne'
  have s := small.const_mul (q:ℝ)
  rw [mul_zero] at s
  have eq : ∀ᶠ n in atTop, (q:ℝ)*mixed (scaledPrefix b) (L n) (f n) =
      -mixed R (L n) (f n) := by
    filter_upwards [s.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num)),
      vanish.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num))] with n a e
    have v := decomposition o (L n) (f n)
    by_cases h : mixed (fun j => (X j:ℤ)) (L n) (f n) = 0
    · rw [h,Int.cast_zero] at v
      linarith
    have w := gap (lattice o (L n) _ _ le_rfl) h
    rw [v] at w
    have k : (1:ℝ) ≤ G (f n) := by exact_mod_cast (show 1 ≤ G (f n) from o.gp _)
    rw [← mul_div_assoc,abs_div,abs_of_pos (weightPos hb _),div_lt_iff₀ (weightPos hb _)] at a
    linarith [o.rep (f n),abs_add_le ((q:ℝ)*mixed (scaledPrefix b) (L n) (f n))
      (mixed R (L n) (f n))]
  have v := t.neg.div ((scale o hb lim).comp hf) one_ne_zero
  rw [div_one,neg_sub] at v
  apply v.congr'
  filter_upwards [eq] with n h
  simp only [Pi.div_apply,Function.comp_apply,← neg_div,← h]
  have := o.qp
  have j := o.rp (f n)
  field_simp

omit o in
include hf lags size ones in
theorem irrational (small : Tendsto (fun n =>
    mixed (scaledPrefix b) (L n) (f n) / repetition b (f n)) atTop (𝓝 0))
    (miss : ¬ Tendsto (fun n => mixed (scaledPrefix b) (L n) (f n) /
      (scaledPrefix b (f n+1)/b (f n))) atTop (𝓝 (d-1))) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,t,h⟩ := data b hb lim rat
  exact miss (forced h hb lim hf lags size ones small)

#print axioms gap
#print axioms forced
#print axioms irrational
end CriticalOrder263
