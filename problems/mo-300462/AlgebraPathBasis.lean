import PathCoordinates

namespace MO300462

universe u

variable (K : Type u) [Field K]

abbrev SurvivingPath := {p : Vertex × Vertex // Allowed p.1 p.2}

def pathBasisVector (p : SurvivingPath) : CounterexampleAlgebra K :=
  imageUnit K p.val.1 p.val.2 p.property.1

theorem pathBasisVector_coordinate (p q : SurvivingPath) :
    pathCoordinate K p.val.1 p.val.2 p.property (pathBasisVector K q) =
      if q = p then 1 else 0 := by
  rw [pathBasisVector, pathCoordinate_imageUnit]
  congr 1
  apply propext
  exact ⟨fun h => Subtype.ext (Prod.ext h.1 h.2),
    fun h => ⟨congrArg (fun x : SurvivingPath => x.val.1) h,
      congrArg (fun x : SurvivingPath => x.val.2) h⟩⟩

set_option maxHeartbeats 800000 in
private theorem pathBasisVector_independent : LinearIndependent K (pathBasisVector K) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  let l := pathCoordinate K p.val.1 p.val.2 p.property
  have he := congrArg l hc
  simp only [map_sum, map_smul, map_zero] at he
  rw [Finset.sum_eq_single p] at he
  · simpa only [l, pathBasisVector_coordinate, if_pos rfl, if_true, smul_eq_mul, mul_one] using he
  · intro j _ hj
    simp only [l, pathBasisVector_coordinate, if_neg hj, smul_zero]
  · simp

private theorem pathBasisVector_spans :
    Submodule.span K (Set.range (pathBasisVector K)) = ⊤ := by
  apply eq_top_iff.mpr
  intro a _
  obtain ⟨c, hc⟩ := path_expansion K a
  rw [hc]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  by_cases h : Allowed i j
  · rw [pathOrZero, dif_pos h]
    exact Submodule.subset_span ⟨⟨(i, j), h⟩, rfl⟩
  · rw [pathOrZero, dif_neg h]
    exact Submodule.zero_mem _

noncomputable def algebraPathBasis : Module.Basis SurvivingPath K (CounterexampleAlgebra K) :=
  Module.Basis.mk (pathBasisVector_independent K) (ge_of_eq (pathBasisVector_spans K))

theorem algebraPathBasis_apply (p : SurvivingPath) :
    algebraPathBasis K p = pathBasisVector K p :=
  Module.Basis.mk_apply _ _ _

end MO300462
