import CurveCost

/-! On the positive branch the normalized denominators decrease to one from above. -/
namespace CurveInput263
open Filter Topology Seed263 ReducedSeries263 DefectLimit263 Curvature263

noncomputable def normB (b : ℕ → ℕ) (i : ℕ) := (b i:ℝ)/A i
noncomputable def quotient (b : ℕ → ℕ) (i : ℕ) := (b i:ℝ)^2/b (i+1)

lemma above {f : ℕ → ℝ} (t : Tendsto f atTop (𝓝 1)) (h : ∀ i, 0 < f i)
    (step : ∀ᶠ i in atTop, f (i+1) < f i ^ 2) : ∀ᶠ i in atTop, 1 < f i := by
  obtain ⟨m,l⟩ := eventually_atTop.1 step
  filter_upwards [eventually_ge_atTop m] with i hi
  by_contra! bad
  have a : f (i+1) < 1 := (l i hi).trans_le (by nlinarith [h i])
  apply a.not_ge
  apply le_of_tendsto t
  filter_upwards [eventually_ge_atTop (i+1)] with j hj
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (l j (by omega)).le.trans (by nlinarith [h j])

variable {b Y : ℕ → ℕ} {n : ℕ} (p : path b Y n)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (pos : ∀ᶠ i in atTop, 0 < F Y i)
include p hb lim pos

theorem error : ∀ᶠ i in atTop, 1/(2*(b i:ℝ)) < quotient b i - rise Y i ∧
    quotient b i - rise Y i ≤ 8/(b i:ℝ) ∧ 16*(b i:ℝ) < b (i+1) := by
  obtain ⟨m,l⟩ := eventually_atTop.1 (CurveGrowth263.barrier p hb lim pos)
  have high : ∀ᶠ i in atTop, 64 < b i := by
    filter_upwards [eventually_ge_atTop (m+64),eventually_ge_atTop n] with i h hi
    have e (j : ℕ) (hj : m ≤ j) : j ≤ m+Y j := by
      induction j,hj using Nat.le_induction with
      | base => omega
      | succ j hj ih => have := (l j hj).1; omega
    have := e (i+1) (by omega)
    have := ((p (i+1)).1.2 i hi (by omega)).2.2.1
    omega
  filter_upwards [high,eventually_ge_atTop m,eventually_ge_atTop n] with i big a u
  have q := (p (i+1)).1.2 i u (by omega)
  have x : 0 < (Y i:ℝ) := by exact_mod_cast q.1
  have y : 0 < (Y (i+1):ℝ) := by exact_mod_cast q.2.1
  have z : 0 < (Y (i+2):ℝ) := by exact_mod_cast q.2.2.2.1
  have B : (64:ℝ) < b i := by exact_mod_cast big
  have C : 0 < (b (i+1):ℝ) := by exact_mod_cast hb _
  have P : 0 < (b i:ℝ) := by linarith
  have r : 1 < rise Y i := by
    unfold rise
    rw [lt_div_iff₀ x,one_mul]
    exact_mod_cast (l i a).1
  have s : rise Y i ≤ 2 := by
    unfold rise
    rw [div_le_iff₀ x]
    exact_mod_cast (show Y (i+1) ≤ 2*Y i by linarith [((p i).2.2.2 i u (by omega)).2.2])
  have t : (Y (i+2):ℝ)/Y i < 4 := by
    rw [div_lt_iff₀ x]
    have w := (div_le_iff₀ x).mp s
    have k : (Y (i+2):ℝ) < 2*Y (i+1) := by exact_mod_cast q.2.2.2.2.1
    linarith
  have e : ((b i:ℝ)+b (i+1))*rise Y i = (b i:ℝ)^2+(Y (i+2):ℝ)/Y i := by
    unfold rise
    field_simp
    exact_mod_cast q.2.2.2.2.2
  have g : (b i:ℝ)^2 < 4*b (i+1) := by
    nlinarith [div_pos z x]
  have k : (b (i+1):ℝ) < (b i:ℝ)^2 := by nlinarith
  unfold quotient
  rw [div_sub' C.ne']
  constructor
  · rw [div_lt_div_iff₀ (by positivity) C]
    have f : (b i:ℝ)/2 < (b i:ℝ)^2-rise Y i*b (i+1) := by nlinarith
    nlinarith
  constructor
  · rw [div_le_div_iff₀ C P]
    have f : (b i:ℝ)^2-rise Y i*b (i+1) ≤ 2*b i := by nlinarith [div_pos z x]
    nlinarith
  · nlinarith

theorem monotone : ∀ᶠ i in atTop, 1 < normB b (i+1) ∧ normB b (i+1) < normB b i := by
  have r := SignRigidity263.regular p hb lim pos
  have e := error p hb lim pos
  have dec : ∀ᶠ i in atTop, quotient b (i+1) < quotient b i := by
    filter_upwards [e,(tendsto_add_atTop_nat 1).eventually e,r] with i a c h
    have bp : 0 < (b i:ℝ) := by exact_mod_cast hb _
    have cp : 0 < (b (i+1):ℝ) := by exact_mod_cast hb _
    have k : 8/(b (i+1):ℝ) < 1/(2*(b i:ℝ)) :=
      (div_lt_div_iff₀ cp (by positivity)).mpr (by linarith [a.2.2])
    linarith [a.1,c.2.1,h.2]
  have t : Tendsto (normB b) atTop (𝓝 1) := by
    have w := lim.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simp only [inv_div,inv_one] at w
    exact w
  have pp (i : ℕ) : 0 < normB b i := div_pos (by exact_mod_cast hb i) (ap _)
  let f := fun i => normB b i / normB b (i+1)
  have fv : Tendsto f atTop (𝓝 1) := by
    have w := t.div (t.comp (tendsto_add_atTop_nat 1)) (by norm_num : (1:ℝ) ≠ 0)
    rw [one_div, inv_one] at w
    exact w
  have eq (i : ℕ) : quotient b i = normB b i ^ 2 / normB b (i+1) := by
    unfold quotient normB
    rw [square]
    have := ap i
    have hp := hb (i+1)
    field_simp
  have step : ∀ᶠ i in atTop, f (i+1) < f i^2 := by
    filter_upwards [dec] with i h
    rw [eq,eq i] at h
    unfold f
    rw [div_pow,div_lt_div_iff₀ (pp _) (pow_pos (pp _) _)]
    rw [div_lt_div_iff₀ (pp _) (pp _)] at h
    linarith
  have d : ∀ᶠ i in atTop, normB b (i+1) < normB b i := by
    filter_upwards [above fv (fun i => div_pos (pp i) (pp _)) step] with i h
    simpa using (lt_div_iff₀ (pp (i+1))).mp h
  exact ((tendsto_add_atTop_nat 1).eventually (SignRigidity263.decreasing t d)).and d

omit p hb lim pos in
theorem necessary (c : ℕ → ℕ) (hc : ∀ i, 0 < c i)
    (t : Tendsto (fun i => A i / c i) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ) / c i)) :
    ∃ Z s, path c Z s ∧ (∃ᶠ i in atTop, 0 < F Z i) ∧
      ((∃ᶠ i in atTop, F Z i < 0) ∨
       ((∀ᶠ i in atTop, 1 < normB c (i+1) ∧ normB c (i+1) < normB c i) ∧
        (∀ᶠ i in atTop, 0 < F Z i ∧ Z i < Z (i+1) ∧ Z i * Z (i+2) < Z (i+1)^2 ∧
          Z i < (Z (i+1)-Z i)^2) ∧ ∃ m, ∀ k : ℕ, (k+2)^2 ≤ 9*Z (m+k))) := by
  obtain ⟨Z,s,a,f,w⟩ := CurveGrowth263.necessary c hc t rat
  exact ⟨Z,s,a,f,w.imp_right fun h => ⟨monotone a hc t (h.1.mono fun _ k => k.1),h⟩⟩

#print axioms above
#print axioms error
#print axioms monotone
#print axioms necessary
end CurveInput263
