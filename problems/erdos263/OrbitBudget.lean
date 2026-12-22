import EventBudget

/-! A necessary quantitative event without any restriction on the height profile. -/
namespace OrbitBudget263
open Filter Joint263 EventBudget263 HankelOrbit263 Topology ReducedSeries263

def profile (g u : ℕ → ℕ) (i : ℕ) : ℤ := X g u i

theorem events {b u v g U : ℕ → ℕ} (h : Orbit b u v g U) :
    ∃ᶠ i in atTop, profile g u i ≤ cost (profile g u) i := by
  apply EventBudget263.frequent
  intro z
  refine (HankelOrbit263.jump h z).mono ?_
  intro i e
  apply lt_sub_iff_add_lt.mpr
  rw [add_comm]
  unfold lift at e
  unfold profile
  exact_mod_cast e

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (bound : ∀ u v g U, Orbit b u v g U →
      ∀ᶠ i in atTop, cost (profile g u) i < profile g u i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  exact events o ((bound _ _ _ _ o).mono (fun _ e => e.not_ge))

#print axioms events
#print axioms irrational
end OrbitBudget263
