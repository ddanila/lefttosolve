import FaroPairedRoots
import FaroSmallCounts

namespace A394819

/-- A projection preserving the row size makes the paired relation right-unique. -/
theorem pairedRightUnique_of_projection_length (width width' n : ℕ)
    (h : (distinctPatterns (((pairedTable width width' n)[n]!).map Prod.snd)).length =
      ((pairedTable width width' n)[n]!).length) :
    PairedRightUnique width width' n := by
  let row := (pairedTable width width' n)[n]!
  let projected := row.map Prod.snd
  have hset : (distinctPatterns projected).toFinset = projected.toFinset := by
    ext word
    simp only [List.mem_toFinset, mem_distinctPatterns]
  have hproj : projected.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (projected : Multiset (List ℕ)))).mp
    change projected.toFinset.card = projected.length
    rw [← hset, List.toFinset_card_of_nodup (distinctPatterns_nodup _), List.length_map]
    exact h
  have hinj := (List.nodup_map_iff_inj_on (f := Prod.snd)
      (pairedTable_last_nodup width width' n)).mp hproj
  intro a b c ha hb
  exact congrArg Prod.fst (hinj (a,c) ((mem_pairedTable width width' n _).mpr ha)
    (b,c) ((mem_pairedTable width width' n _).mpr hb) rfl)

theorem pairedRightUnique_of_row_length {width width' n : ℕ}
    (hw : 0 < width) (hw' : 0 < width') (hn : 0 < n)
    (h : ((pairedTable width width' n)[n]!).length = patternCount n width') :
    PairedRightUnique width width' n :=
  pairedRightUnique_of_projection_length width width' n
    ((congrArg Prod.snd (pairedTable_projection_counts hw hw' hn)).trans h.symm)

theorem pairedTable_length_swap (width width' n : ℕ) :
    ((pairedTable width' width n)[n]!).length = ((pairedTable width width' n)[n]!).length := by
  let original := (pairedTable width width' n)[n]!
  have hs : ((pairedTable width' width n)[n]!).Perm (original.map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup (pairedTable_last_nodup width' width n) ?_).mpr
    · intro pair
      rw [mem_pairedTable, List.mem_map]
      constructor
      · intro h
        exact ⟨pair.swap, (mem_pairedTable _ _ _ _).mpr h.swap, Prod.swap_swap _⟩
      · rintro ⟨other, ho, rfl⟩
        exact ((mem_pairedTable _ _ _ _).mp ho).swap
    · exact (pairedTable_last_nodup width width' n).map_on fun _ _ _ _ he =>
        by simpa only [Prod.swap_swap] using congrArg Prod.swap he
  simpa only [List.length_map] using hs.length_eq

theorem patternCount_eq_of_paired_unique {width width' n : ℕ}
    (hw : 0 < width) (hw' : 0 < width') (hn : 0 < n)
    (hr : PairedRightUnique width width' n) (hl : PairedRightUnique width' width n) :
    patternCount n width = patternCount n width' := by
  let row := (pairedTable width width' n)[n]!
  have hnd := pairedTable_last_nodup width width' n
  have hright : (row.map Prod.snd).Nodup := by
    apply hnd.map_on
    intro x hx y hy he
    obtain ⟨x,c⟩ := x
    obtain ⟨y,d⟩ := y
    change c = d at he
    subst d
    exact Prod.ext (hr x y c ((mem_pairedTable _ _ _ _).mp hx)
      ((mem_pairedTable _ _ _ _).mp hy)) rfl
  have hleft : (row.map Prod.fst).Nodup := by
    apply hnd.map_on
    intro x hx y hy he
    obtain ⟨c,x⟩ := x
    obtain ⟨d,y⟩ := y
    change c = d at he
    subst d
    exact Prod.ext rfl (hl x y c ((mem_pairedTable _ _ _ _).mp hx).swap
      ((mem_pairedTable _ _ _ _).mp hy).swap)
  have sameSize (words : List (List ℕ)) (h : words.Nodup) :
      (distinctPatterns words).length = words.length := by
    apply List.Perm.length_eq
    exact (List.perm_ext_iff_of_nodup (distinctPatterns_nodup words) h).mpr
      (fun word => mem_distinctPatterns word words)
  have hproj := pairedTable_projection_counts hw hw' hn
  dsimp only at hproj
  change ((distinctPatterns (row.map Prod.fst)).length,
    (distinctPatterns (row.map Prod.snd)).length) = _ at hproj
  rw [sameSize _ hleft, sameSize _ hright, List.length_map, List.length_map] at hproj
  exact (congrArg Prod.fst hproj).symm.trans (congrArg Prod.snd hproj)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem widthsSixSeven_rightUnique_throughFive (n : ℕ) (hn : n ≤ 5) :
    PairedRightUnique 6 7 n := by
  apply pairedRightUnique_of_projection_length
  interval_cases n <;> decide +kernel

theorem widthsSevenSix_rightUnique_throughFive (n : ℕ) (hn : n ≤ 5) :
    PairedRightUnique 7 6 n := by
  apply pairedRightUnique_of_projection_length
  interval_cases n <;> decide +kernel

private theorem sixBlock_paired_length : ((pairedTable 6 7 6)[6]!).length = 430 := by
  decide +kernel

theorem widthsSixSeven_rightUnique_six : PairedRightUnique 6 7 6 :=
  pairedRightUnique_of_row_length (by decide) (by decide) (by decide)
    (sixBlock_paired_length.trans patternCount_six_seven.symm)

theorem widthsSevenSix_rightUnique_six : PairedRightUnique 7 6 6 :=
  pairedRightUnique_of_row_length (by decide) (by decide) (by decide)
    ((pairedTable_length_swap 6 7 6).trans (sixBlock_paired_length.trans patternCount_six_six.symm))

end A394819
