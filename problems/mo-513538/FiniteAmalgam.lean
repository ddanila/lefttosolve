import OMAStatements.S_mo_513538

namespace MO513538

open OMA.S_mo_513538

/-- Two families agree on every set supported by their shared anchor. -/
def AgreeOn {A B : Finset ℕ} (F : Family A) (G : Family B) (S : Finset ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ S → (T ∈ F.members ↔ T ∈ G.members)

private theorem mixed_inter_mem {A B : Finset ℕ} (F : Family A) (G : Family B)
    (hFA : A ∩ B ∈ F.members) (hGB : A ∩ B ∈ G.members)
    (h : AgreeOn F G (A ∩ B)) {X Y : Finset ℕ}
    (hX : X ∈ F.members) (hY : Y ∈ G.members) :
    X ∩ Y ∈ F.members := by
  have htrace : Y ∩ (A ∩ B) ∈ F.members :=
    (h _ Finset.inter_subset_right).mpr (G.inter_mem hY hGB)
  have he : X ∩ Y = (X ∩ (A ∩ B)) ∩ (Y ∩ (A ∩ B)) := by
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨hx, hy⟩ =>
      ⟨⟨hx, F.subset_ground hX hx, G.subset_ground hY hy⟩,
        ⟨hy, F.subset_ground hX hx, G.subset_ground hY hy⟩⟩,
      fun h => ⟨h.1.1, h.2.1⟩⟩
  rw [he]
  exact F.inter_mem (F.inter_mem hX hFA) htrace

private theorem subset_ground_union {A B : Finset ℕ} (F : Family A) (G : Family B)
    {T : Finset ℕ} (hT : T ∈ insert (A ∪ B) (F.members ∪ G.members)) : T ⊆ A ∪ B := by
  rcases Finset.mem_insert.mp hT with rfl | hT
  · exact Finset.Subset.rfl
  · rcases Finset.mem_union.mp hT with hF | hG
    · exact (F.subset_ground hF).trans Finset.subset_union_left
    · exact (G.subset_ground hG).trans Finset.subset_union_right

/-- Glue two families with matching traces on the intersection of their grounds. -/
def amalgam {A B : Finset ℕ} (F : Family A) (G : Family B)
    (hFA : A ∩ B ∈ F.members) (hGB : A ∩ B ∈ G.members)
    (h : AgreeOn F G (A ∩ B)) : Family (A ∪ B) where
  members := insert (A ∪ B) (F.members ∪ G.members)
  empty_mem := Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl F.empty_mem))
  ground_mem := Finset.mem_insert_self _ _
  subset_ground := subset_ground_union F G
  inter_mem := by
    intro X Y hX hY
    have hXu := subset_ground_union F G hX
    have hYu := subset_ground_union F G hY
    rcases Finset.mem_insert.mp hX with rfl | hX
    · rwa [Finset.inter_eq_right.mpr hYu]
    rcases Finset.mem_insert.mp hY with rfl | hY
    · rw [Finset.inter_eq_left.mpr hXu]
      exact Finset.mem_insert_of_mem hX
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hX with hX | hX <;>
      rcases Finset.mem_union.mp hY with hY | hY
    · exact Or.inl (F.inter_mem hX hY)
    · exact Or.inl (mixed_inter_mem F G hFA hGB h hX hY)
    · exact Or.inl (Finset.inter_comm Y X ▸ mixed_inter_mem F G hFA hGB h hY hX)
    · exact Or.inr (G.inter_mem hX hY)

theorem amalgam_trace_left {A B : Finset ℕ} (F : Family A) (G : Family B)
    (hFA : A ∩ B ∈ F.members) (hGB : A ∩ B ∈ G.members)
    (h : AgreeOn F G (A ∩ B)) :
    AgreeOn (amalgam F G hFA hGB h) F A := by
  intro T hT
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · have he := Finset.Subset.antisymm hT (Finset.subset_union_left : A ⊆ A ∪ B)
      exact he.symm ▸ F.ground_mem
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hm
      · exact (h T (fun x hx => Finset.mem_inter.mpr ⟨hT hx, G.subset_ground hm hx⟩)).mpr hm
  · intro hm
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl hm))

theorem amalgam_trace_right {A B : Finset ℕ} (F : Family A) (G : Family B)
    (hFA : A ∩ B ∈ F.members) (hGB : A ∩ B ∈ G.members)
    (h : AgreeOn F G (A ∩ B)) :
    AgreeOn (amalgam F G hFA hGB h) G B := by
  intro T hT
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · have he := Finset.Subset.antisymm hT (Finset.subset_union_right : B ⊆ A ∪ B)
      exact he.symm ▸ G.ground_mem
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact (h T (fun x hx => Finset.mem_inter.mpr ⟨F.subset_ground hm hx, hT hx⟩)).mp hm
      · exact hm
  · intro hm
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr hm))

end MO513538
