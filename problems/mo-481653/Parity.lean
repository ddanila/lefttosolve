import Mathlib
import OMAStatements.S_mo_481653

namespace MO481653

open OMA.S_mo_481653
open scoped Classical

private theorem degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    degree G v = G.degree v := by
  classical
  rw [degree, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

theorem sum_profile_constants (m a b : ℕ) :
    (∑ v : Fin (2 * m), if v.val < m then a else b) = m * a + m * b := by
  rw [two_mul, Fin.sum_univ_add]
  have hi (i : Fin m) : ¬ m + i.val < m := by omega
  simp [Fin.castAdd, Fin.natAdd, hi]

theorem halfFactor_even {m : ℕ} {G : SimpleGraph (Fin (2 * m))} (h : HasHalfFactor m G) :
    Even m := by
  classical
  obtain ⟨H, _, hH⟩ := h
  have hh := H.sum_degrees_eq_twice_card_edges
  have hc : (∑ v, degree H v) = 2 * H.edgeFinset.card := by
    simpa only [degree_eq] using hh
  simp_rw [hH, sum_profile_constants] at hc
  exact ⟨H.edgeFinset.card - 2 * m, by omega⟩

theorem probability_odd (m : ℕ) (hm : Odd m) : probability m = 0 := by
  have : IsEmpty {G : Profile m // HasHalfFactor m G.val} := ⟨fun G => by
    obtain ⟨k, hk⟩ := hm
    obtain ⟨l, hl⟩ := halfFactor_even G.property
    omega⟩
  simp [probability]

theorem componentDegreeSum_dvd_four {n : ℕ} {G H : SimpleGraph (Fin n)} (hHG : H ≤ G)
    (hdeg : ∀ w, 2 * degree H w = degree G w) (v : Fin n) : 4 ∣ componentDegreeSum G v := by
  let C : Set (Fin n) := {w | G.Reachable v w}
  have hclosed (w : C) : H.neighborSet w ⊆ C := by
    intro z hz
    change G.Reachable v z
    exact w.property.trans ((SimpleGraph.le_iff_adj.mp hHG _ _
      ((H.mem_neighborSet _ _).mp hz)).reachable)
  have he (w : C) : degree G w = 2 * (H.induce C).degree w := by
    rw [SimpleGraph.degree_induce_of_neighborSet_subset (hclosed w), ← degree_eq, hdeg w]
  have hsum : componentDegreeSum G v = ∑ w : C, degree G w := by
    unfold componentDegreeSum
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun w => by simp [C]) _
  rw [hsum]
  simp_rw [he]
  rw [← Finset.mul_sum, (H.induce C).sum_degrees_eq_twice_card_edges]
  simp [← mul_assoc]

theorem connected_componentDegreeSum {m : ℕ} (G : Profile m) (hG : G.val.Connected)
    (v : Fin (2 * m)) : componentDegreeSum G.val v = 10 * m := by
  unfold componentDegreeSum
  have hr (w : Fin (2 * m)) : G.val.Reachable v w := hG.preconnected v w
  simp_rw [hr, if_true, G.property, sum_profile_constants]
  omega

end MO481653
