import WindowGlue

/-! An exact finite-window target. A surviving but nonconvergent seed
need not be eliminated from the coarse band. -/
namespace FiniteTarget263
open Filter Finset Topology WindowGlue263 Frontier263 ReducedSeries263 Seed263

def close (b : ℕ → ℕ) (i d : ℕ) : Prop := dist (A i / b i) 1 < 1/((d:ℝ)+1)

def passes (n d L k : ℕ) (a : ℕ × ℕ × ℕ) : Prop :=
  ∃ b X : ℕ → ℕ, (∀ i, 0 < b i) ∧ window b X n k ∧ key b X n = a ∧
    ∀ i ≥ n+L, i ≤ n+k → close b i d

def empty (n : ℕ) := ∃ d : ℕ, ∀ L : ℕ, ∀ᶠ k in atTop,
  ∀ a ∈ seeds n, ¬ passes n d L k a

lemma one {n : ℕ} (ban : ∀ b X : ℕ → ℕ, (∀ i, 0 < b i) → path b X n →
    ¬ Tendsto (fun i => A i / b i) atTop (𝓝 1)) (a : ℕ × ℕ × ℕ) :
    ∀ᶠ d in atTop, ∀ L : ℕ, ∀ᶠ k in atTop, ¬ passes n d L k a := by
  by_cases live : ∀ k : ℕ, ∃ b X : ℕ → ℕ, (∀ i, 0 < b i) ∧ window b X n k ∧ key b X n = a
  · obtain ⟨b,X,hb,p,s⟩ := glue live
    have no := ban b X hb p
    rw [Metric.tendsto_nhds] at no
    obtain ⟨ε,t⟩ := not_forall.mp no
    obtain ⟨ep,bad⟩ := Classical.not_imp.mp t
    obtain ⟨D,hD⟩ := exists_nat_gt (1/ε)
    filter_upwards [eventually_ge_atTop D] with d hd
    intro L
    have f : ∃ i ≥ n+L, ε ≤ dist (A i / b i) 1 := by
      by_contra! h
      exact bad (eventually_atTop.2 ⟨n+L,h⟩)
    obtain ⟨i,hi,e⟩ := f
    filter_upwards [eventually_ge_atTop i] with k ik
    rintro ⟨c,Y,_,w,t,ok⟩
    have eq := agree (p k) w (s.trans t.symm) (show n ≤ i by omega) (by omega) (by omega)
    have z := ok i hi (by omega)
    unfold close at z
    rw [← (show b i = c i from congrArg Prod.fst eq)] at z
    have le : (D:ℝ) ≤ d := by exact_mod_cast hd
    have small : 1/((d:ℝ)+1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ ep).mp hD]
    exact e.not_gt (z.trans small)
  obtain ⟨j,hj⟩ := not_forall.mp live
  exact Eventually.of_forall fun d L => by
    filter_upwards [eventually_ge_atTop j] with k jk
    rintro ⟨b,X,hb,h,t,_⟩
    apply hj
    exact ⟨b,X,hb,⟨⟨fun i ni ij => h.1.1 i ni (by omega),
      fun i ni ij => h.1.2 i ni (by omega)⟩,h.2.1,h.2.2.1,
      fun i ni ij => h.2.2.2 i ni (by omega)⟩,t⟩

theorem finite (n : ℕ) : empty n ↔
    ∀ b X : ℕ → ℕ, (∀ i, 0 < b i) → path b X n →
      ¬ Tendsto (fun i => A i / b i) atTop (𝓝 1) := by
  constructor
  · rintro ⟨d,test⟩ b X hb p lim
    obtain ⟨l,hl⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.mp lim (1/((d:ℝ)+1)) (by positivity))
    obtain ⟨k,hk⟩ := (test l).exists
    exact hk _ (WindowGlue263.mem (p k)) ⟨b,X,hb,p k,rfl,fun i hi _ => hl i (by omega)⟩
  intro ban
  obtain ⟨d,hd⟩ := ((eventually_all_finset (seeds n)).mpr (fun a _ => one ban a)).exists
  exact ⟨d,fun L => (eventually_all_finset (seeds n)).mpr (fun a ha => hd a ha L)⟩

theorem target :
    (∀ b : ℕ → ℕ, (∀ i, 0 < b i) → Tendsto (fun i => A i / b i) atTop (𝓝 1) →
      Irrational (∑' i, (1:ℝ) / b i)) ↔ ∀ N : ℕ, ∃ n ≥ N, empty n := by
  simp only [finite]
  exact Seed263.target

#print axioms one
#print axioms finite
#print axioms target
end FiniteTarget263
