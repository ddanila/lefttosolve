import StridePeriod

/-! A non-quasipolynomial path needs simultaneous excursions on whole intervals of scales. -/
namespace StrideExcursions263
open Filter Topology ReducedSeries263 Orbit263 OriginSignal263 StrideSwitch263

def Both (b : ℕ → ℕ) (k n s : ℕ) : Prop :=
  ∃ i j, n ≤ i ∧ i ≤ 52*n+35 ∧ n ≤ j ∧ j ≤ 52*n+35 ∧ i%s = j%s ∧
    k*sample b s n i ≤ -repetition b i ∧ repetition b j ≤ k*sample b s n j

theorem excursions {b : ℕ → ℕ} {k n s : ℕ} (h : ¬ Good b k n s) : Both b k n s := by
  unfold Good at h
  push Not at h
  obtain ⟨a,_,⟨i,l,r,e,u⟩,j,p,q,t,v⟩ := h
  exact ⟨i,j,l,r,p,q,e.trans t.symm,u,v⟩

def Runs (b : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∃ᶠ n in atTop, ∀ m ≤ n, 34*n ≤ 37*m → Both b k m 2 ∧ Both b k m 3

theorem failed {b : ℕ → ℕ} (h : ¬ Covered b) : Runs b := by
  unfold Covered at h
  obtain ⟨k,v⟩ := not_forall.mp h
  refine ⟨k,(not_eventually.mp v).mono ?_⟩
  intro n bad m l r
  have t := not_or.mp (show ¬ (Good b k m 2 ∨ Good b k m 3) from
    fun u => bad ⟨m,l,r,u⟩)
  exact ⟨excursions t.1,excursions t.2⟩

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o hb lim in
theorem alternatives : Tail X 2 ∨ Tail X 3 ∨ Runs b := by
  by_cases h : Covered b
  · rcases eitherTail o hb lim h with a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (failed h))

include hb lim in
theorem irrational (no : ¬ Runs b)
    (bad : ¬ StridePeriod263.Periodic b 2 ∧ ¬ StridePeriod263.Periodic b 3) :
    Irrational (∑' i, (1:ℝ)/b i) :=
  StridePeriod263.irrational hb lim (Classical.byContradiction fun h => no (failed h)) bad

#print axioms excursions
#print axioms failed
#print axioms alternatives
#print axioms irrational
end StrideExcursions263
