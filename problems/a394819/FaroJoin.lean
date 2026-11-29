import FaroSubwords

namespace A394819

open OMA.S_oeis_a394819

private def joinRename (left right : List ℕ) (a : ℕ) : ℕ :=
  if a ∈ left then left.eraseDups.idxOf a
  else right.eraseDups.idxOf a + left.eraseDups.length

private theorem joinRename_injective (left right : List ℕ) :
    Set.InjOn (joinRename left right) {a | a ∈ left ++ right} := by
  intro a ha b hb he
  change a ∈ left ++ right at ha
  change b ∈ left ++ right at hb
  by_cases hal : a ∈ left <;> by_cases hbl : b ∈ left
  · simp only [joinRename, if_pos hal, if_pos hbl] at he
    exact normalization_injective left hal hbl he
  · simp only [joinRename, if_pos hal, if_neg hbl] at he
    have hlt := List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr hal)
    omega
  · simp only [joinRename, if_neg hal, if_pos hbl] at he
    have hlt := List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr hbl)
    omega
  · simp only [joinRename, if_neg hal, if_neg hbl, Nat.add_right_cancel_iff] at he
    exact normalization_injective right ((List.mem_append.mp ha).resolve_left hal)
      ((List.mem_append.mp hb).resolve_left hbl) he

theorem canonical_faro_join (left right : List ℕ) (hd : left.Disjoint right)
    (hl : 0 < left.length) (hr : 0 < right.length)
    (hdiv : left.length ∣ right.length ∨ right.length ∣ left.length) :
    canonical (faro left right) =
      canonical (faro (canonical left) ((canonical right).map (· + left.eraseDups.length))) := by
  have hleft : left.map (joinRename left right) = canonical left := by
    unfold canonical
    apply List.map_congr_left
    intro a ha
    simp [joinRename, ha]
  have hright : right.map (joinRename left right) =
      (canonical right).map (· + left.eraseDups.length) := by
    rw [canonical, List.map_map]
    apply List.map_congr_left
    intro a ha
    simp [joinRename, show a ∉ left from fun h => hd h ha]
  have hp := faro_perm left right hl hr hdiv
  have hinj : Set.InjOn (joinRename left right) {a | a ∈ faro left right} :=
    fun _ ha _ hb he => joinRename_injective left right (hp.mem_iff.mp ha) (hp.mem_iff.mp hb) he
  rw [← hleft, ← hright, ← map_faro]
  exact (canonical_map_on _ _ hinj).symm

theorem canonical_append_disjoint (left right : List ℕ) (hd : left.Disjoint right) :
    canonical (left ++ right) =
      canonical left ++ (canonical right).map (· + left.eraseDups.length) := by
  have hremove : right.removeAll left = right := by
    apply List.filter_eq_self.mpr
    intro a ha
    have hnot : a ∉ left := fun hl => hd hl ha
    simp [hnot]
  have hdedup : (left ++ right).eraseDups = left.eraseDups ++ right.eraseDups := by
    rw [List.eraseDups_append, hremove]
  simp only [canonical, hdedup, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro a ha
    exact List.idxOf_append_of_mem (List.mem_eraseDups.mpr ha)
  · apply List.map_congr_left
    intro a ha
    have hnot : a ∉ left.eraseDups := fun hl => hd (List.mem_eraseDups.mp hl) ha
    rw [List.idxOf_append_of_notMem hnot]
    exact Nat.add_comm _ _

end A394819
