import VertexFiltration
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]
variable {M : Type u} [AddCommGroup M] [Module (OppositeAlgebra K) M]

set_option maxHeartbeats 800000 in
private theorem vertexTail_shortExact (q : Vertex) :
    ∃ S : ShortComplex (ModuleCat.{u} (OppositeAlgebra K)),
      S.X₁ = ModuleCat.of (OppositeAlgebra K)
        (vertexTail K (q.val + 1) : Submodule (OppositeAlgebra K) M) ∧
      S.X₂ = ModuleCat.of (OppositeAlgebra K)
        (vertexTail K q.val : Submodule (OppositeAlgebra K) M) ∧
      S.X₃ = ModuleCat.of (OppositeAlgebra K)
        ((vertexTail K q.val : Submodule (OppositeAlgebra K) M) ⧸ nextVertexTail K q) ∧
      S.ShortExact := by
  let L : Submodule (OppositeAlgebra K) M := vertexTail K (q.val + 1)
  let N : Submodule (OppositeAlgebra K) M := vertexTail K q.val
  let P := nextVertexTail (M := M) K q
  let f := L.inclusion (show L ≤ N from vertexTail_mono K (Nat.le_succ _))
  have hr : f.range = P := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
  have hw : P.mkQ.comp f = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hr ▸ LinearMap.mem_range_self f x)
  let S := ModuleCat.shortComplexOfCompEqZero f P.mkQ hw
  refine ⟨S, rfl, rfl, rfl, ?_⟩
  refine {
    exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr ?_,
    mono_f := ?_, epi_g := ?_ }
  · change f.range = LinearMap.ker P.mkQ
    rw [hr, Submodule.ker_mkQ]
  · exact (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective (vertexTail_mono K (Nat.le_succ q.val)))
  · exact (ModuleCat.epi_iff_surjective _).mpr P.mkQ_surjective

set_option maxHeartbeats 800000 in
theorem hasProjectiveDimensionLE_of_vertex_layers (d : ℕ)
    (layer : ∀ q : Vertex, HasProjectiveDimensionLE
      (ModuleCat.of (OppositeAlgebra K)
        ((vertexTail K q.val : Submodule (OppositeAlgebra K) M) ⧸ nextVertexTail K q)) d) :
    HasProjectiveDimensionLE (ModuleCat.of (OppositeAlgebra K) M) d := by
  have htail (k : ℕ) (hk : k ≤ 7) : HasProjectiveDimensionLE
      (ModuleCat.of (OppositeAlgebra K)
        (vertexTail K (7 - k) : Submodule (OppositeAlgebra K) M)) d := by
    induction k with
    | zero =>
      rw [Nat.sub_zero, vertexTail_seven]
      let B := ModuleCat.of (OppositeAlgebra K) (⊥ : Submodule (OppositeAlgebra K) M)
      have hz : IsZero B := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
      let : HasProjectiveDimensionLT B 0 := hz.hasProjectiveDimensionLT_zero
      exact hasProjectiveDimensionLT_of_ge B 0 _ (by omega)
    | succ k ih =>
      let q : Vertex := ⟨7 - (k + 1), by omega⟩
      obtain ⟨S, h₁, h₂, h₃, hS⟩ := vertexTail_shortExact (M := M) K q
      have hn : q.val + 1 = 7 - k := by dsimp [q]; omega
      have hleft := ih (by omega)
      have hr := layer q
      rw [← hn, ← h₁] at hleft
      rw [← h₃] at hr
      exact h₂ ▸ hS.hasProjectiveDimensionLT_X₂ _ hleft hr
  have h := htail 7 (by omega)
  rw [Nat.sub_self, vertexTail_zero] at h
  let : HasProjectiveDimensionLE _ d := h
  exact hasProjectiveDimensionLT_of_iso (Submodule.topEquiv.toModuleIso) _

end MO300462
