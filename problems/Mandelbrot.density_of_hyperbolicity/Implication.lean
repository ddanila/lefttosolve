import FormalConjectures.Wikipedia.Mandelbrot

/-!
Comparison with Kaarel Kurik's mandelbrot_locallyConnected,
PALOMAR-2026-12-25-000167 v1. Local connectivity, Schleicher's interior implication and
McMullen's characterization of the bifurcation locus are external inputs.
Source at 1927e00ddc59c199d6968d699b3ab8f20c5e8296, lean/Challenge.lean.
-/

open Filter Bornology Mandelbrot

namespace MLCAttracting

def criticalBounded : Set ℂ :=
  {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}

theorem sameSet : mandelbrotSet = criticalBounded := by
  ext c
  constructor
  · intro hc
    rw [mandelbrotSet_eq] at hc
    exact isBounded_iff_forall_norm_le.mpr ⟨2, Set.forall_mem_range.mpr hc⟩
  · intro hb ht
    have h := ht hb
    rw [mem_map, mem_atTop_sets] at h
    obtain ⟨n, hn⟩ := h
    exact hn n le_rfl ⟨n, rfl⟩

/-- A periodic point in the finite plane with multiplier of norm below one. -/
def finiteCycle (c : ℂ) (m : ℕ) : Prop :=
  ∃ z : ℂ, (fun u => u ^ 2 + c)^[m] z = z ∧ ‖deriv ((fun u => u ^ 2 + c)^[m]) z‖ < 1

def attracting := {c : ℂ | ∃ m z, IsAttractingCycle (fun u => u ^ 2 + c) m z}

theorem finiteCycle_mem {c : ℂ} {m : ℕ} (hm : 0 < m) (h : finiteCycle c m) :
    c ∈ attracting := by
  obtain ⟨z, hz, hder⟩ := h
  have hd : Differentiable ℂ (fun u : ℂ => u ^ 2 + c) := by fun_prop
  exact ⟨m, z, hm, hz, hd.iterate m z, hder⟩

/-- At infinity a polynomial has a fixed point. The first disjunct
allows it when encoding the period of a cycle on the sphere. -/
def boundaryPeriods : Prop :=
  ∀ c ∈ frontier mandelbrotSet, ∀ U : Set ℂ, IsOpen U → c ∈ U →
    ∀ B : ℕ, ∃ d ∈ U, ∃ m : ℕ, B < m ∧ (m = 1 ∨ finiteCycle d m)

theorem boundary (h : boundaryPeriods) :
    frontier mandelbrotSet ⊆ closure attracting := by
  intro c hc
  rw [mem_closure_iff]
  intro U hopen hU
  obtain ⟨d, hd, m, hm, hcy⟩ := h c hc U hopen hU 1
  exact ⟨d, hd, finiteCycle_mem (by omega : 0 < m) (hcy.resolve_left (by omega))⟩

theorem transfer
    (h : LocallyConnectedSpace {c : ℂ | Bornology.IsBounded
      (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)})
    (hint : LocallyConnectedSpace mandelbrotSet →
      ∀ c ∈ interior mandelbrotSet, ∃ m : ℕ, 0 < m ∧ finiteCycle c m)
    (hb : boundaryPeriods) :
    type_of% @Mandelbrot.density_of_hyperbolicity := by
  have hl : LocallyConnectedSpace mandelbrotSet := by rw [sameSet]; exact h
  intro c hc
  by_cases hi : c ∈ interior mandelbrotSet
  · obtain ⟨m, hm, hcy⟩ := hint hl c hi
    exact subset_closure (finiteCycle_mem hm hcy)
  · exact boundary hb ⟨subset_closure hc, hi⟩

#print axioms sameSet
#print axioms finiteCycle_mem
#print axioms boundary
#print axioms transfer

end MLCAttracting
