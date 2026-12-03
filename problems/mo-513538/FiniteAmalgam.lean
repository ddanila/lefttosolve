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

/-- Transport a finite family along a map that is injective on its ground. -/
def imageFamily {A : Finset ℕ} (F : Family A) (f : ℕ → ℕ)
    (hf : Set.InjOn f (A : Set ℕ)) : Family (A.image f) where
  members := F.members.image (fun T => T.image f)
  empty_mem := Finset.mem_image.mpr ⟨∅, F.empty_mem, Finset.image_empty f⟩
  ground_mem := Finset.mem_image_of_mem _ F.ground_mem
  subset_ground := by
    intro T hT
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.image_subset_image (F.subset_ground hX)
  inter_mem := by
    intro U V hU hV
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hV
    refine Finset.mem_image.mpr ⟨X ∩ Y, F.inter_mem hX hY, ?_⟩
    apply Finset.image_inter_of_injOn X Y
    apply hf.mono
    rw [← Finset.coe_union]
    exact Finset.union_subset (F.subset_ground hX) (F.subset_ground hY)

theorem mem_imageFamily {A : Finset ℕ} (F : Family A) (f : ℕ → ℕ)
    (hf : Set.InjOn f (A : Set ℕ)) {X : Finset ℕ} (hX : X ⊆ A) :
    X ∈ F.members ↔ X.image f ∈ (imageFamily F f hf).members := by
  constructor
  · exact Finset.mem_image_of_mem _
  · intro hm
    obtain ⟨Y, hY, he⟩ := Finset.mem_image.mp hm
    rwa [← (Finset.image_eq_image_iff_of_injOn hf (F.subset_ground hY) hX).mp he]

/-- Extend an anchor isomorphism by placing all new points beyond the current ground. -/
theorem extend_finite {A B S T : Finset ℕ} (F : Family A) (G : Family B)
    (hS : S ∈ F.members) (hT : T ∈ G.members)
    (iso : LocalIso (F.members : Set (Finset ℕ)) (G.members : Set (Finset ℕ)) S T) :
    ∃ (D : Finset ℕ) (H : Family D), B ⊆ D ∧ AgreeOn H G B ∧
      ∃ C ∈ H.members,
        ∃ g : LocalIso (F.members : Set (Finset ℕ)) (H.members : Set (Finset ℕ)) A C,
          Set.EqOn g.pointMap iso.pointMap (S : Set ℕ) := by
  let f (n : ℕ) := if n ∈ S then iso.pointMap n else B.sup id + 1 + n
  have fresh {n : ℕ} (hn : n ∉ S) : f n ∉ B := by
    intro hb
    have hh : f n ≤ B.sup id := Finset.le_sup (f := id) hb
    simp only [f, if_neg hn] at hh
    omega
  have maps {n : ℕ} (hn : n ∈ S) : f n ∈ T := by
    have ht : iso.pointMap n ∈ T := iso.bijOn.mapsTo hn
    simpa only [f, if_pos hn] using ht
  have hf : Set.InjOn f (A : Set ℕ) := by
    intro x hx y hy he
    by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S
    · exact iso.bijOn.injOn hxs hys (by simpa only [f, if_pos hxs, if_pos hys] using he)
    · exact (fresh hys (he ▸ G.subset_ground hT (maps hxs))).elim
    · exact (fresh hxs (he.symm ▸ G.subset_ground hT (maps hys))).elim
    · simp only [f, if_neg hxs, if_neg hys, Nat.add_left_cancel_iff] at he
      exact he
  have hST : S.image f = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact maps hy
    · intro hx
      obtain ⟨y, hy, he⟩ := iso.bijOn.surjOn hx
      have hy' : y ∈ S := hy
      exact Finset.mem_image.mpr ⟨y, hy', by simpa only [f, if_pos hy'] using he⟩
  let C := A.image f
  let J := imageFamily F f hf
  have hCT : C ∩ B = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hxB⟩ := Finset.mem_inter.mp hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact maps (by by_contra hn; exact fresh hn hxB)
    · intro hx
      apply Finset.mem_inter.mpr
      refine ⟨Finset.image_subset_image (F.subset_ground hS) ?_, G.subset_ground hT hx⟩
      rwa [hST]
  have hTJ : T ∈ J.members := by
    rw [← hST]
    exact (mem_imageFamily F f hf (F.subset_ground hS)).mp hS
  have hAgree : AgreeOn J G (C ∩ B) := by
    rw [hCT]
    intro X hX
    have hpre : X ⊆ S.image f := hST.symm ▸ hX
    obtain ⟨Y, hY, rfl⟩ := Finset.subset_image_iff.mp hpre
    have hy : Y.image f = Y.image iso.pointMap :=
      Finset.image_congr (fun n hn => by simp only [f, if_pos (hY hn)])
    exact (mem_imageFamily F f hf (hY.trans (F.subset_ground hS))).symm.trans
      (by rw [hy]; exact iso.mem_iff Y hY)
  let H := amalgam J G (hCT.symm ▸ hTJ) (hCT.symm ▸ hT) hAgree
  have hHC : AgreeOn H J C := amalgam_trace_left _ _ _ _ _
  have hHB : AgreeOn H G B := amalgam_trace_right _ _ _ _ _
  refine ⟨C ∪ B, H, Finset.subset_union_right, hHB, C,
    (hHC C Finset.Subset.rfl).mpr J.ground_mem, ?_⟩
  refine ⟨⟨f, ?_, ?_⟩, fun n hn => if_pos hn⟩
  · exact ⟨fun _ h => Finset.mem_image_of_mem _ h, hf, Finset.surjOn_iff_subset_image.mpr Finset.Subset.rfl⟩
  · intro X hX
    exact (mem_imageFamily F f hf hX).trans
      ((hHC _ (Finset.image_subset_image hX)).symm)

end MO513538
