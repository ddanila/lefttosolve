import SignRigidity

/-! Integer rounding gives a quadratic lower bound on the positive branch. -/
namespace CurveGrowth263
open Filter Topology Seed263 ReducedSeries263 DefectLimit263 Curvature263 HankelOrbit263
open SignRigidity263

lemma roundStep {x y z : ℕ} (a : x < y) (bound : (y-x)^2 ≤ x) (h : x*z < y^2) :
    z ≤ y+(y-x) := by
  by_contra! no
  have t := Nat.mul_le_mul_left x (show y+(y-x)+1 ≤ z by omega)
  have e := Nat.sub_add_cancel a.le
  generalize y-x = d at *
  nlinarith [congrArg (fun v : ℕ => v^2) e, congrArg (fun v : ℕ => x*v) e]

lemma quadratic {Y : ℕ → ℕ} {m : ℕ} (a : 0 < Y m)
    (h : ∀ i ≥ m, Y i < Y (i+1) ∧ Y i < (Y (i+1)-Y i)^2) (k : ℕ) :
    (k+2)^2 ≤ 9*Y (m+k) := by
  induction k with
  | zero => simp only [Nat.zero_add,Nat.add_zero]; omega
  | succ k ih =>
    obtain ⟨inc,b⟩ := h (m+k) (by omega)
    have t : k+2 < 3*(Y (m+k+1)-Y (m+k)) := by
      by_contra! no
      nlinarith [Nat.pow_le_pow_left no 2]
    rw [← Nat.add_assoc]
    nlinarith [Nat.sub_add_cancel inc.le]

variable {b Y : ℕ → ℕ} {n : ℕ} (p : path b Y n)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include p hb lim

theorem barrier (pos : ∀ᶠ i in atTop, 0 < F Y i) :
    ∀ᶠ i in atTop, Y i < Y (i+1) ∧ Y i * Y (i+2) < Y (i+1)^2 ∧
      Y i < (Y (i+1)-Y i)^2 := by
  have t : ∀ᶠ i in atTop, Y i < Y (i+1) ∧ Y i * Y (i+2) < Y (i+1)^2 := by
    filter_upwards [regular p hb lim pos,eventually_ge_atTop n] with i h hi
    have q := (p (i+1)).1.2 i hi (by omega)
    have x := q.1
    have y := q.2.1
    unfold rise at h
    have a := (lt_div_iff₀ (by positivity)).mp h.1
    have c := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h.2
    rw [one_mul] at a
    rw [mul_comm] at c
    exact ⟨by exact_mod_cast a, by rw [sq]; exact_mod_cast c⟩
  obtain ⟨m,l⟩ := eventually_atTop.1 t
  filter_upwards [eventually_ge_atTop m] with i hi
  refine ⟨(l i hi).1,(l i hi).2,?_⟩
  by_contra! small
  let d := Y (i+1)-Y i
  have step (j : ℕ) (hj : i ≤ j) : Y i ≤ Y j ∧ Y (j+1)-Y j ≤ d := by
    induction j,hj using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j hj ih =>
      have u := l j (by omega)
      have v := roundStep u.1 ((Nat.pow_le_pow_left ih.2 2).trans (small.trans ih.1)) u.2
      exact ⟨ih.1.trans u.1.le,by change Y (j+2)-Y (j+1) ≤ d; omega⟩
  obtain ⟨j,hj,big⟩ := frequently_atTop.1 (jumps p hb lim d) i
  unfold lift at big
  have r : Y j+d < Y (j+1) := by exact_mod_cast big
  have v := (step j hj).2
  omega

omit p hb lim in
theorem necessary (c : ℕ → ℕ) (hc : ∀ i, 0 < c i)
    (t : Tendsto (fun i => A i / c i) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ) / c i)) :
    ∃ Z s, path c Z s ∧ (∃ᶠ i in atTop, 0 < F Z i) ∧
      ((∃ᶠ i in atTop, F Z i < 0) ∨
       ((∀ᶠ i in atTop, 0 < F Z i ∧ Z i < Z (i+1) ∧ Z i * Z (i+2) < Z (i+1)^2 ∧
         Z i < (Z (i+1)-Z i)^2) ∧ ∃ m, ∀ k : ℕ, (k+2)^2 ≤ 9*Z (m+k))) := by
  obtain ⟨Z,h⟩ := Frontier263.necessary c hc t rat
  obtain ⟨s,w⟩ := h.exists
  have a : path c Z s := fun j => (w j).1
  refine ⟨Z,s,a,SignRigidity263.recurrent a hc t,?_⟩
  by_cases neg : ∃ᶠ i in atTop, F Z i < 0
  · exact Or.inl neg
  have pos : ∀ᶠ i in atTop, 0 < F Z i := by
    have nn := not_frequently.mp neg
    filter_upwards [nn,eventually_ge_atTop s,eventually_ge_atTop 2] with i b l u
    exact lt_of_le_of_ne (le_of_not_gt b) (nonzero a l u).symm
  have v := barrier a hc t pos
  obtain ⟨m,r⟩ := eventually_atTop.1 (v.and (eventually_ge_atTop s))
  have x := ((a (m+1)).1.2 m (r m le_rfl).2 (by omega)).1
  exact Or.inr ⟨pos.and v,m,quadratic x (fun i hi => ⟨(r i hi).1.1,(r i hi).1.2.2⟩)⟩

#print axioms roundStep
#print axioms quadratic
#print axioms barrier
#print axioms necessary
end CurveGrowth263
