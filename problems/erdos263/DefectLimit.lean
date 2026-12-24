import DefectTower

/-! The second sequence on convergent paths and its forced error. -/
namespace DefectLimit263
open Filter Topology Seed263 ReducedSeries263 FixedPower263 DefectTower263

noncomputable def rise (X : ℕ → ℕ) (i : ℕ) := (X (i+1):ℝ)/X i
noncomputable def shape (X : ℕ → ℕ) (i : ℕ) :=
  2*rise X i*rise X (i+1) - rise X i ^ 2

variable {b X : ℕ → ℕ} {n s : ℕ} (p : path b X n)
include p

theorem rises (hb : ∀ i, 0 < b i) (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) :
    Tendsto (rise X) atTop (𝓝 1) := by
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim (Seed263.rational p hb lim)
  apply (HankelOrbit263.limit o).congr'
  filter_upwards [HankelOrbit263.pairs o hb lim,eventually_ge_atTop n] with i a ni
  have t := (p (i+1)).1.2 i ni (by omega)
  have e := Triples263.unique _ _ _ _ _ _ _ _ t a
  unfold rise HankelOrbit263.lift
  apply (div_eq_div_iff (by exact_mod_cast a.1.ne') (by exact_mod_cast t.1.ne')).mpr
  rw [mul_comm,mul_comm _ (↑(HankelOrbit263.X g u i) : ℝ)]
  exact_mod_cast e

theorem factor (ns : n ≤ s) (late : 2 ≤ s) (k : ℕ) :
    (E b X s k : ℝ) = ((weight X s k:ℝ)*X (s+k))^2*shape X (s+k) := by
  have h := (p (s+k+1)).1.2 (s+k) (by omega) (by omega)
  have x : 0 < (X (s+k):ℝ) := by exact_mod_cast h.1
  have y : 0 < (X (s+k+1):ℝ) := by exact_mod_cast h.2.1
  unfold E shape rise
  rw [defect p ns late,add_sub_cancel_left]
  push_cast
  field_simp

theorem ratio (ns : n ≤ s) (late : 2 ≤ s) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) :
    Tendsto (fun k => (E b X s (k+1):ℝ)/(E b X s k:ℝ)^2) atTop (𝓝 4) := by
  have t := rises p hb lim
  have a : Tendsto (shape X) atTop (𝓝 1) := by
    have z := (((t.const_mul 2).mul (t.comp (tendsto_add_atTop_nat 1))).sub (t.pow 2))
    norm_num at z
    exact z
  have sh : Tendsto (fun k : ℕ => s+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k s) tendsto_id
  have r : Tendsto (fun k => rise X (s+k)) atTop (𝓝 1) := t.comp sh
  have d : Tendsto (fun k => shape X (s+k)) atTop (𝓝 1) := a.comp sh
  have j : Tendsto (fun k => shape X (s+k+1)) atTop (𝓝 1) :=
    a.comp ((tendsto_add_atTop_nat 1).comp sh)
  have z := (((r.pow 2).const_mul 4).mul j).div (d.pow 2) (by norm_num)
  norm_num at z
  apply z.congr'
  filter_upwards [d.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with k hk
  have h := (p (s+k+1)).1.2 (s+k) (by omega) (by omega)
  have x : 0 < (X (s+k):ℝ) := by exact_mod_cast h.1
  have w : 0 < (weight X s k:ℝ) := by
    by_contra! no
    have eq := le_antisymm no (Nat.cast_nonneg _)
    have l : 0 < (E b X s k:ℝ) := by
      exact_mod_cast (sub_pos.mpr (positive p ns late k))
    rw [factor p ns late,eq] at l
    simp at l
  change 0 < shape X (s+k) at hk
  change 4*rise X (s+k)^2*shape X (s+k+1)/shape X (s+k)^2 = _
  rw [factor p ns late, factor p ns late,weight,← Nat.add_assoc]
  push_cast
  unfold rise
  field_simp
  ring

omit p in
theorem necessary (c : ℕ → ℕ) (hc : ∀ i, 0 < c i)
    (lim : Tendsto (fun i => A i / c i) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ) / c i)) :
    ∃ Y : ℕ → ℕ, ∀ᶠ i in atTop,
      Tendsto (fun k => (E c Y i (k+1):ℝ)/(E c Y i k:ℝ)^2) atTop (𝓝 4) ∧
      ∀ r k, B Y i k ^ (2^(r+1)) ≤ (T c Y i r k).natAbs := by
  obtain ⟨Y,h⟩ := Frontier263.necessary c hc lim rat
  refine ⟨Y,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with i hi l
  have a : path c Y i := fun j => (hi j).1
  exact ⟨ratio a le_rfl l hc lim,lower a le_rfl l⟩

#print axioms rises
#print axioms factor
#print axioms ratio
#print axioms necessary
end DefectLimit263
