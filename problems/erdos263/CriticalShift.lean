import CriticalOrder

/-! The quadratic correction at the sign transition, including mixed lags. -/
namespace CriticalShift263
open Filter Topology ReducedSeries263 Seed263 Orbit263 OriginSignal263 MovingOrder263

noncomputable def coeff (ls : List ℕ) : ℝ :=
  (ls.count 1:ℝ)*((ls.count 1:ℝ)-1)/2 - ls.count 2

theorem third {R : ℕ → ℝ} (pos : ∀ i, 0 < R i) (i r : ℕ)
    (down : ∀ j ≥ i+2, R (j+1) ≤ R j ∧ 2*(r:ℝ)*R (j+1) ≤ R j)
    (ls : List ℕ) (lags : ∀ l ∈ ls, 0 < l) (len : ls.length ≤ r) :
    |mixed R ls i - (R i - (ls.count 1:ℝ)*R (i+1) + coeff ls * R (i+2))| ≤
      (ls.length:ℝ)^3 * R (i+3) := by
  induction ls with
  | nil => simp [mixed,coeff]
  | cons l ls ih =>
    have lp := lags l (by simp)
    have h : ∀ x ∈ ls, 0 < x := fun x hx => lags x (by simp [hx])
    have m : ls.length ≤ r := by simp at len; omega
    have e := abs_le.mp (ih h m)
    have w := mul_nonneg (Nat.cast_nonneg (α := ℝ) ls.length) (pos (i+3)).le
    have v := mul_nonneg (sq_nonneg (ls.length:ℝ)) (pos (i+3)).le
    rw [mixed, List.length_cons]
    by_cases one : l = 1
    · subst l
      have u : coeff (1::ls) = coeff ls + ls.count 1 := by
        simp [coeff]
        ring
      rw [u]
      simp only [List.count_cons_self,Nat.cast_add,Nat.cast_one]
      have y := abs_le.mp (CriticalOrder263.second pos (i+1) r down ls h m)
      apply abs_le.mpr
      constructor <;> linarith [e.1,e.2,y.1,y.2,pos (i+3)]
    have y := envelope pos (i+2) r down ls h m (i+l) (by omega)
    rw [List.count_cons_of_ne one]
    push_cast
    by_cases two : l = 2
    · subst l
      have u : coeff (2::ls) = coeff ls - 1 := by
        simp [coeff]
        ring
      rw [u]
      apply abs_le.mpr
      constructor <;> linarith [e.1,e.2,y.1,y.2.1,pos (i+3)]
    have t (j : ℕ) (hj : i+3 ≤ j) : R j ≤ R (i+3) := by
      induction j,hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ht => exact ((down j (by omega)).1).trans ht
    have u : coeff (l::ls) = coeff ls := by
      rw [coeff, List.count_cons_of_ne one,List.count_cons_of_ne two,coeff]
    rw [u]
    apply abs_le.mpr
    constructor <;> linarith [e.1,e.2,y.2.1,y.2.2,t (i+l) (by omega),pos (i+l),pos (i+3)]

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include o hb lim

theorem expansion : ∀ᶠ i in atTop, ∀ ls : List ℕ, (∀ l ∈ ls, 0 < l) →
    8*(ls.length:ℝ) ≤ A (i+2) →
    |mixed R ls i - (R i - (ls.count 1:ℝ)*R (i+1) + coeff ls * R (i+2))| ≤
      (ls.length:ℝ)^3 * R (i+3) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((fast o hb lim).and (OriginFloor263.shrink o hb lim))
  filter_upwards [eventually_ge_atTop m] with i mi
  intro ls lags len
  apply third o.rp i ls.length _ ls lags le_rfl
  intro j hj
  have t := hm j (by omega)
  have s := t.2
  rw [← OriginFloor263.remainder o hb lim,← OriginFloor263.remainder o hb lim] at s
  have mono : A (i+2) ≤ A j := by
    unfold A
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  exact ⟨by linarith [o.rp (j+1)],by
    linarith [t.1,mul_le_mul_of_nonneg_right (len.trans mono) (o.rp (j+1)).le]⟩

#print axioms third
#print axioms expansion

theorem half {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) {L : ℕ → List ℕ}
    (lags : ∀ n, ∀ l ∈ L n, 0 < l) {c : ℝ}
    (size : Tendsto (fun n => ((L n).length:ℝ)/A (f n)) atTop (𝓝 c))
    (ones : Tendsto (fun n => ((L n).count 1:ℝ)/A (f n)) atTop (𝓝 1)) :
    Tendsto (fun n => mixed R (L n) (f n)/R (f n+1) -
      (R (f n)/R (f n+1) - ((L n).count 1:ℝ))) atTop (𝓝 (1/2)) := by
  have inv := (CriticalOrder263.large.comp hf).inv_tendsto_atTop
  have sm := (size.mul (inv.pow 3)).const_mul 8
  norm_num at sm
  have ok : ∀ᶠ n in atTop, 8*((L n).length:ℝ) ≤ A (f n+2) := by
    filter_upwards [sm.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n h
    rw [square,square]
    have := ap (f n)
    field_simp at h
    nlinarith
  have sc : Tendsto (fun n => ((L n).count 2:ℝ)/A (f n)^2) atTop (𝓝 0) := by
    have d := size.mul inv
    rw [mul_zero] at d
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d
    · intro n
      exact div_nonneg (by positivity) (sq_nonneg _)
    · intro n
      simp only [Pi.inv_apply,Function.comp_apply]
      have := ap (f n)
      field_simp
      exact_mod_cast List.count_le_length
  have coef := ((ones.mul (ones.sub inv)).div_const 2).sub sc
  have y := (CriticalOrder263.ratio o hb lim).comp ((tendsto_add_atTop_nat 1).comp hf)
  have w := (CriticalOrder263.ratio o hb lim).comp ((tendsto_add_atTop_nat 2).comp hf)
  have bd := ((((size.pow 3).mul y).mul w).mul (inv.pow 3))
  have lo := (coef.mul y).sub bd
  have hi := (coef.mul y).add bd
  norm_num at lo hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [ok,hf.eventually (expansion o hb lim)] with n len h
    have t := abs_le.mp (h (L n) (lags n) len)
    have a := ap (f n)
    have b1 := o.rp (f n+1)
    have b2 := o.rp (f n+2)
    simp only [square]
    unfold coeff at t
    field_simp
    linarith [t.1,t.2]

#print axioms half
end CriticalShift263
