import PrimitiveBlockBounds
import Witness

namespace A398490

open OMA.S_oeis_a398490
open scoped Real

/-- The counterexample radius has no integer polygon with more than 153 sides. -/
theorem polygon_upper_bound (k : ℕ) (h : Inscribable radius k) : k ≤ 153 := by
  obtain ⟨d, a, b, M, θ, hdata, hθ, hsum, hpartition⟩ :=
    inscribable_quadrant_partition (by decide : 0 < radius) h
  suffices hlt : k < 154 by omega
  apply polygon_bound_of_block_density d θ hsum
  intro t
  classical
  let s := Finset.univ.filter fun j => d j = d t
  let e := (Fintype.equivFin (↥s)).symm
  have hclass (j : ↥s) : d j = d t := (Finset.mem_filter.mp j.property).2
  have he : (∑ j, θ (e j)) = ∑ j ∈ s, θ j :=
    (e.sum_comp (fun j => θ j)).trans (Finset.sum_coe_sort s θ)
  have hle : ∑ j ∈ s, θ j ≤ π := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun j _ _ => (hθ j).le)
  obtain ⟨q, hq⟩ := hpartition t
  change (∑ j ∈ s, θ j) = _ at hq
  have hbound := primitive_block_density (hdata t).1
    (fun j => a (e j)) (fun j => b (e j)) (fun j => M (e j)) (fun j => θ (e j)) q
    (fun j => (hdata (e j)).2.2.1) (fun j => (hdata (e j)).2.2.2.1)
    (fun j => (hdata (e j)).2.1) (fun j => (hdata (e j)).2.2.2.2.1)
    (fun j => by rw [← hclass (e j)]; exact (hdata (e j)).2.2.2.2.2.1)
    (fun j => hθ (e j)) (he.trans_le hle) (he.trans hq)
    (fun j => (hdata (e j)).2.2.2.2.2.2.1)
  simpa only [he, Fintype.card_coe] using hbound

/-- The verified 153-sided polygon refutes the conjecture at an odd radius. -/
theorem counterexample : ¬ (type_of% @OMA.S_oeis_a398490.main) :=
  disproof_of_bounds polygon_153 polygon_upper_bound

end A398490
