import OMAStatements.S_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected

/-!
Comparison with Kaarel Kurik's mandelbrot_locallyConnected,
PALOMAR-2026-12-25-000167 v1. The proof of local connectivity is the external input.
Source at 1927e00ddc59c199d6968d699b3ab8f20c5e8296, lean/Challenge.lean.
-/

open OMA.S_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected

namespace MLCComparison

def criticalBounded : Set ℂ :=
  {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}

theorem sameSet : mandelbrot = criticalBounded := by
  ext c
  simp only [mandelbrot, criticalBounded, Set.mem_ofPred_eq,
    isBounded_iff_forall_norm_le, Set.forall_mem_range]
  rfl

theorem equivalent :
    (type_of% @OMA.S_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected.main) ↔
      LocallyConnectedSpace criticalBounded := by
  rw [sameSet]

theorem transfer
    (h : LocallyConnectedSpace {c : ℂ | Bornology.IsBounded
      (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}) :
    type_of% @OMA.S_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected.main :=
  equivalent.mpr h

#print axioms sameSet
#print axioms equivalent
#print axioms transfer

end MLCComparison
