import ClosingEdge

namespace Erdos99Local

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every nonempty union of face walks uses at least four darts.
If it has exactly four, it is one simple quadrilateral. -/
theorem region_four_darts (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (S : Finset G.Dart) (ne : S.Nonempty)
    (closed : ∀ d ∈ S, faceSuccessor rotation d ∈ S) :
    let f := faceSuccessor rotation
    4 ≤ S.card ∧ (S.card = 4 → ∀ d ∈ S, f (f (f (f d))) = d ∧
      Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst]) := by
  classical
  let f := faceSuccessor rotation
  have one (d : G.Dart) : f d ≠ d := faceSuccessor_ne rotation d
  have two (d : G.Dart) : f (f d) ≠ d := by
    intro eq
    have inj := faceSuccessor_four_distinct_vertices conn size rotation orbit
      d (f d) d (f d) rfl eq rfl eq
    exact (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) rfl)
  have three (d : G.Dart) : f (f (f d)) ≠ d :=
    fun h => free (triangle_of_faceSuccessor_three rotation d h)
  let firstFour (d : G.Dart) : Finset G.Dart := {f (f (f d)), f (f d), f d, d}
  have count (d : G.Dart) : (firstFour d).card = 4 := by
    simp [firstFour, one, two, three]
  have sub (d : G.Dart) (hd : d ∈ S) : firstFour d ⊆ S := by
    intro y hy
    simp only [firstFour, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact closed _ (closed _ (closed _ hd))
    · exact closed _ (closed _ hd)
    · exact closed _ hd
    · exact hd
  obtain ⟨x, hx⟩ := ne
  refine ⟨(count x).symm.trans_le (card_le_card (sub x hx)), ?_⟩
  intro h d hd
  have eq := eq_of_subset_of_card_le (sub d hd) (by rw [count, h])
  have last : f (f (f (f d))) ∈ firstFour d := by
    rw [eq]
    exact closed _ (closed _ (closed _ (closed _ hd)))
  simp [firstFour, one, two, three] at last
  exact ⟨last, faceSuccessor_four_distinct_vertices conn size rotation orbit
    d (f d) (f (f d)) (f (f (f d))) rfl rfl rfl last⟩

#print axioms region_four_darts

/-- Count by components directly. This only uses a lower bound on
the number of regions, and allows several walks per region. -/
theorem mixed_count_of_regions [DecidableEq V] [DecidableRel G.Adj]
    (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] [DecidableEq C] (region : G.Dart → C)
    (onto : Function.Surjective region)
    (same : ∀ d, region (faceSuccessor rotation d) = region d)
    (lower : G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C)
    (outer : C) (covers : ∀ d : diameter.Dart, ∃ e, region e = outer ∧ e.fst = d.fst) :
    let exterior := univ.filter (fun e => region e = outer)
    let f := faceSuccessor rotation
    G.edgeFinset.card + diameter.edgeFinset.card + 2 ≤ 2 * Fintype.card V ∧
    (G.edgeFinset.card + diameter.edgeFinset.card + 2 = 2 * Fintype.card V →
      exterior.image (fun e => e.fst) = univ.image (fun d : diameter.Dart => d.fst) ∧
      Set.InjOn (fun e : G.Dart => e.fst) exterior ∧
      G.edgeFinset.card + 2 = Fintype.card V + Fintype.card C ∧
      ∀ d, region d ≠ outer →
        (univ.filter (fun e => region e = region d)).card = 4 ∧
        f (f (f (f d))) = d ∧
        Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst]) := by
  let darts (c : C) := univ.filter (fun e => region e = c)
  let length (c : C) := (darts c).card
  let inner := univ.erase outer
  have nonempty (c : C) : (darts c).Nonempty := by
    obtain ⟨d, rfl⟩ := onto c
    exact ⟨d, by simp [darts]⟩
  have closed (c : C) (d : G.Dart) (hd : d ∈ darts c) : faceSuccessor rotation d ∈ darts c := by
    simpa [darts, same] using hd
  have four (c : C) := region_four_darts conn size free rotation orbit (darts c)
    (nonempty c) (closed c)
  obtain ⟨ends, slots⟩ := exterior_slots_of_matching diameter matching (darts outer) (by
    intro d
    obtain ⟨e, he, eq⟩ := covers d
    exact ⟨e, by simp [darts, he], eq⟩)
  change 2 * diameter.edgeFinset.card ≤ length outer at ends
  have total : ∑ c, length c = 2 * G.edgeFinset.card := by
    unfold length darts
    rw [sum_card_fiberwise_eq_card_filter]
    simp [G.dart_card_eq_twice_card_edges]
  have split : (∑ c ∈ inner, length c) + length outer = 2 * G.edgeFinset.card :=
    (sum_erase_add _ _ (mem_univ outer)).trans total
  have nc : inner.card + 1 = Fintype.card C := by
    simpa [inner] using card_erase_add_one (mem_univ outer)
  have base : (∑ _c ∈ inner, (4 : ℕ)) = 4 * inner.card := by simp [Nat.mul_comm]
  have small : ∀ c ∈ inner, 4 ≤ length c := fun c _ => (four c).1
  have bound := sum_le_sum small
  refine ⟨by omega, ?_⟩
  intro eq
  have sharp : (∑ _c ∈ inner, (4 : ℕ)) = ∑ c ∈ inner, length c := by omega
  obtain ⟨vertices, unique⟩ := slots (show length outer = _ by omega)
  refine ⟨vertices, unique, by omega, ?_⟩
  intro d hd
  have exactFour : length (region d) = 4 :=
    ((sum_eq_sum_iff_of_le small).mp sharp _ (by simp [inner, hd] : region d ∈ inner)).symm
  exact ⟨exactFour, (four _).2 exactFour d (by simp [darts])⟩

#print axioms mixed_count_of_regions

end Erdos99Local
