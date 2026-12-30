import FormalConjectures.Wikipedia.Mandelbrot

/-!
Comparison with Kaarel Kurik's mandelbrot_locallyConnected,
PALOMAR-2026-12-25-000167 v1. The proof of local connectivity is the external input.
Source at 1927e00ddc59c199d6968d699b3ab8f20c5e8296, lean/Challenge.lean.
-/

open Filter Bornology Mandelbrot

namespace MLCNonescape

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

theorem equivalent :
    (type_of% @Mandelbrot.MLC) ↔ LocallyConnectedSpace criticalBounded := by
  rw [sameSet]

theorem transfer
    (h : LocallyConnectedSpace {c : ℂ | Bornology.IsBounded
      (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}) :
    type_of% @Mandelbrot.MLC :=
  equivalent.mpr h

#print axioms sameSet
#print axioms equivalent
#print axioms transfer

end MLCNonescape
