import OriginFloor

/-! Quantified negative excursions and input-only irrationality criteria. -/
namespace OriginBudget263
open Filter Topology ReducedSeries263 Orbit263 OriginSignal263 OriginGrowth263
open CurveInput263 InputSign263

noncomputable def paid (b : ℕ → ℕ) (i : ℕ) :=
  if H b i < 0 then repetition b i / scaledPrefix b i else 0

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include o hb lim

theorem gap : ∀ᶠ i in atTop, 0 < H b i ∨ (H b i < 0 ∧ 1/(2*(q:ℝ)) < loss b i) := by
  filter_upwards [OriginFloor263.floor o hb lim,separation o hb] with i t v
  by_cases a : H b i < 0
  · exact Or.inr ⟨a,(v.1 (t.2.2.2.mp a)).2⟩
  have g : 0 ≤ change X i := le_of_not_gt (mt t.2.2.2.mpr a)
  left
  by_contra! no
  have z : H b i = 0 := le_antisymm no (le_of_not_gt a)
  have f := t.1
  simp [signal,z] at f
  omega

theorem flat_iff : Tendsto (loss b) atTop (𝓝 0) ↔ ∀ᶠ i in atTop, 0 < H b i := by
  constructor
  · intro l
    have := o.qp
    filter_upwards [gap o hb lim,l.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/(2*(q:ℝ)) by positivity))] with i h t
    exact h.resolve_right fun a => a.2.not_ge t.le
  · intro h
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with i a
    have z : 0 < scaledPrefix b i := div_pos
      (by exact_mod_cast Finset.prod_pos fun i _ => hb i) (by exact_mod_cast hb i)
    simp [loss,signal,max_eq_left (neg_nonpos.mpr (mul_pos z a).le)]

theorem charge : ∀ᶠ i in atTop, paid b i ≤ 2*(q:ℝ)*max 0 (-H b i) := by
  filter_upwards [gap o hb lim] with i h
  have qp := o.qp
  unfold paid
  split_ifs with a
  · have s := (h.resolve_left a.not_gt).2
    have z : 0 < scaledPrefix b i := div_pos
      (by exact_mod_cast Finset.prod_pos fun i _ => hb i) (by exact_mod_cast hb i)
    unfold loss signal at s
    rw [max_eq_right (neg_nonneg.mpr (mul_neg_of_pos_of_neg z a).le),
      div_lt_div_iff₀ (by positivity) (weightPos hb i)] at s
    rw [max_eq_right (neg_nonneg.mpr a.le),div_le_iff₀ z]
    linarith
  · positivity

theorem total (rat : ¬ Irrational (∑' n, (1:ℝ) / b n))
    (pos : ∀ᶠ i in atTop, 0 < test b i) :
    ∀ᶠ m in atTop, ∀ k : ℕ, (∑ j ∈ Finset.range k, paid b (m+j)) ≤
      12*q*((quotient b m-1)^2-(quotient b (m+k)-1)^2) := by
  obtain ⟨n,h⟩ := eventually_atTop.1 (charge o hb lim)
  filter_upwards [OriginBranches263.budget b hb lim rat pos,eventually_ge_atTop n] with m u l
  intro k
  have qp := o.qp
  calc
    _ ≤ ∑ j ∈ Finset.range k, 2*(q:ℝ)*max 0 (-H b (m+j)) :=
      Finset.sum_le_sum fun j _ => h (m+j) (by omega)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (u k) (show (0:ℝ) ≤ 2*q by positivity)]

omit o in
theorem tiny (weak : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, H b i ≤ 0 ∧ loss b i < ε) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨a,Y,g,r,h⟩ := data b hb lim rat
  have := h.qp
  apply weak (1/(2*a)) (by positivity)
  filter_upwards [gap h hb lim] with i u
  exact fun v => (u.resolve_left (not_lt.mpr v.1)).2.not_ge v.2.le

omit o in
theorem alternating (rat : ¬ Irrational (∑' n, (1:ℝ) / b n))
    (osc : ∃ᶠ i in atTop, test b i < 0)
    (slow : ¬ Tendsto (size b) atTop atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in atTop, H b i < 0 ∧ ε < loss b i := by
  obtain ⟨a,Y,g,r,h⟩ := data b hb lim rat
  have := h.qp
  refine ⟨1/(2*a),by positivity,?_⟩
  intro no
  apply slow
  apply OriginBranches263.oscillating b hb lim rat _ osc
  apply (flat_iff h hb lim).mpr
  filter_upwards [gap h hb lim,no] with i u v
  exact u.resolve_right v

#print axioms gap
#print axioms flat_iff
#print axioms charge
#print axioms total
#print axioms tiny
#print axioms alternating
end OriginBudget263
