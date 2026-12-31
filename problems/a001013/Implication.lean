import OMAStatements.S_oeis_a001013
import a034878.Implication

/-!
The multiset formulation of the factorial conjecture is equivalent to
the list formulation. This equivalence does not assume the classification.
-/

namespace A001013
open OMA.S_oeis_a001013

theorem products (n : ℕ) :
    IsJordanPolya n ↔ OMA.S_oeis_a034878.IsJordanPolya n := by
  constructor
  · rintro ⟨s, _, h⟩
    refine ⟨s.toList, ?_⟩
    rw [← Multiset.coe_toList s] at h
    simpa using h
  · rintro ⟨l, h⟩
    refine ⟨↑(A034878.strip l), fun j hj => ?_, ?_⟩
    · exact (A034878.mem_strip.mp (Multiset.mem_coe.mp hj)).2
    · simpa using (A034878.prod_strip l).trans h

theorem smaller (n : ℕ) :
    FactorialOfSmaller n ↔ OMA.S_oeis_a034878.InA034878 n := by
  constructor
  · rintro ⟨s, b, h⟩
    refine ⟨s.toList, fun j hj => (b j (by simpa using hj)).2, ?_⟩
    rw [← Multiset.coe_toList s] at h
    simpa using h
  · rintro ⟨l, b, h⟩
    refine ⟨↑(A034878.strip l), fun j hj => ?_, ?_⟩
    · obtain ⟨he, h2⟩ := A034878.mem_strip.mp (Multiset.mem_coe.mp hj)
      exact ⟨h2, b j he⟩
    · simpa using (A034878.prod_strip l).trans h

theorem equivalent :
    (type_of% @OMA.S_oeis_a001013.main) ↔ (type_of% @OMA.S_oeis_a034878.main) := by
  constructor
  · intro hm n hn
    by_cases h : n ∈ ({2, 9, 10} : Set ℕ)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl
      · simp [A034878.no_two]
      · simp [A034878.boundary.2.2.2.2.1]
      · simp [A034878.boundary.2.2.2.2.2.2.1]
    have eq := hm n hn h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rw [products, smaller] at eq
    tauto
  · intro hm n hn h
    rw [products, smaller, hm n hn]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    tauto

theorem transfer (hc : A075082.Classification) : type_of% @OMA.S_oeis_a001013.main :=
  equivalent.mpr (A034878.transfer hc)

#print axioms products
#print axioms smaller
#print axioms equivalent
#print axioms transfer

end A001013
