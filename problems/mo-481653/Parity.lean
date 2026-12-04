import Mathlib
import OMAStatements.S_mo_481653
import MO481653.Euler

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

theorem halfDegrees_iff_componentDegreeSum {n : ℕ} (G : SimpleGraph (Fin n))
    (hd : ∀ v, Even (degree G v)) :
    (∃ H : SimpleGraph (Fin n), H ≤ G ∧ ∀ v, 2 * degree H v = degree G v) ↔
      ∀ v, 4 ∣ componentDegreeSum G v := by
  constructor
  · rintro ⟨H, hHG, hH⟩ v
    exact componentDegreeSum_dvd_four hHG hH v
  · intro hm
    have hg (C : G.ConnectedComponent) (w : C) : C.toSimpleGraph.degree w = degree G w := by
      rw [degree_eq]
      exact component_degree_eq C w
    have he (C : G.ConnectedComponent) : Even C.toSimpleGraph.edgeFinset.card := by
      obtain ⟨v, hv⟩ := C.nonempty_supp
      have hsum : componentDegreeSum G v = ∑ w : C, degree G w := by
        unfold componentDegreeSum
        rw [← Finset.sum_filter]
        apply Finset.sum_subtype
        intro w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← SimpleGraph.ConnectedComponent.eq, (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hv]
        exact eq_comm
      have hh := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
      simp_rw [hg] at hh
      obtain ⟨k, hk⟩ := hm v
      rw [hsum, hh] at hk
      exact ⟨k, by omega⟩
    obtain ⟨H, hHG, hH⟩ := halfDegrees_of_even_components G (fun x => by
      rw [← degree_eq]; exact hd x) he
    exact ⟨H, hHG, fun x => by simpa only [degree_eq] using hH x⟩

theorem connected_hasHalfFactor_iff_even {m : ℕ} (G : Profile m) (hG : G.val.Connected) :
    HasHalfFactor m G.val ↔ Even m := by
  refine ⟨halfFactor_even, fun hm => ?_⟩
  have hd (v : Fin (2 * m)) : Even (degree G.val v) := by
    rw [G.property v]
    split <;> decide
  have hdiv (v : Fin (2 * m)) : 4 ∣ componentDegreeSum G.val v := by
    rw [connected_componentDegreeSum G hG]
    obtain ⟨k, hk⟩ := hm
    exact ⟨5 * k, by omega⟩
  obtain ⟨H, hHG, hH⟩ := (halfDegrees_iff_componentDegreeSum G.val hd).mpr hdiv
  refine ⟨H, hHG, fun v => ?_⟩
  have h := hH v
  rw [G.property v] at h
  by_cases hv : v.val < m <;> simp [hv] at h ⊢ <;> omega

noncomputable def connectedProbability (m : ℕ) : ℝ :=
  (Nat.card {G : Profile m // G.val.Connected} : ℝ) / (Nat.card (Profile m) : ℝ)

theorem connectedProbability_le_probability {m : ℕ} (hm : Even m) :
    connectedProbability m ≤ probability m := by
  let f (G : {G : Profile m // G.val.Connected}) :
      {G : Profile m // HasHalfFactor m G.val} :=
    ⟨G.val, (connected_hasHalfFactor_iff_even G.val G.property).mpr hm⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : {G : Profile m // HasHalfFactor m G.val} => z.val) h)
  have hc := Nat.card_le_card_of_injective f hf
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem probability_le_one (m : ℕ) : probability m ≤ 1 := by
  have hc := Nat.card_le_card_of_injective
    (fun G : {G : Profile m // HasHalfFactor m G.val} => G.val) Subtype.val_injective
  by_cases h : Nat.card (Profile m) = 0
  · simp only [probability, h, Nat.cast_zero, div_zero, zero_le_one]
  · have hpos : (0 : ℝ) < Nat.card (Profile m) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact (div_le_one hpos).mpr (by exact_mod_cast hc)

theorem probability_even_limit_of_connected_limit
    (h : Filter.Tendsto (fun k : ℕ => connectedProbability (2 * k)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k : ℕ => probability (2 * k)) Filter.atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun k => connectedProbability_le_probability ⟨k, two_mul k⟩) (fun k => probability_le_one (2 * k))

end MO481653
