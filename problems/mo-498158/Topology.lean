import Mathlib
-- This fragment follows the merged statement in the checker input.

namespace MO498158

open OMA.S_mo_498158

private noncomputable def apex : Vertex → ℝ := Pi.single 6 1

private theorem apex_mem {edges : Finset (Finset Vertex)} (he : edges.Nonempty) :
    apex ∈ realization (joinEdge edges) := by
  classical
  obtain ⟨e, he⟩ := he
  refine ⟨?_, ?_, e, he, ?_⟩
  · intro v
    by_cases h : v = 6 <;> simp [apex, h]
  · simp [apex]
  · intro v hv
    have hn := (Finset.mem_filter.mp hv).2
    have hv6 : v = 6 := by
      by_contra h
      exact hn (by simp [apex, h])
    simp [hv6]

theorem simplyConnected_joinEdge {edges : Finset (Finset Vertex)} (he : edges.Nonempty) :
    SimplyConnectedSpace ↥(realization (joinEdge edges)) := by
  classical
  have hs : StarConvex ℝ apex (realization (joinEdge edges)) := by
    intro x hx a b ha hb hab
    obtain ⟨hx0, hx1, e, he', hxe⟩ := hx
    refine ⟨?_, ?_, e, he', ?_⟩
    · intro v
      exact add_nonneg (mul_nonneg ha ((apex_mem he).1 v)) (mul_nonneg hb (hx0 v))
    · change ∑ v, (a * apex v + b * x v) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (apex_mem he).2.1, hx1, mul_one, mul_one, hab]
    · intro v hv
      have hn := (Finset.mem_filter.mp hv).2
      by_contra hout
      have hv6 : v ≠ 6 := fun h => hout (by simp [h])
      have hapex : apex v = 0 := by simp [apex, hv6]
      have hzero : x v = 0 := by
        by_contra hp
        exact hout (hxe (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
      exact hn (by simp [Pi.add_apply, Pi.smul_apply, hapex, hzero])
  have : ContractibleSpace ↥(realization (joinEdge edges)) :=
    hs.contractibleSpace ⟨apex, apex_mem he⟩
  infer_instance

end MO498158
