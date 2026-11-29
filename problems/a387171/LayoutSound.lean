import LayoutSearch

namespace A387171

theorem enumerate_sound (tiles : List Rectangle) (k : ℕ) (cells : List Cell)
    {layout : List Rectangle} (member : layout ∈ enumerate tiles k cells) :
    layout.length = k ∧ (∀ r ∈ layout, r ∈ tiles) ∧
      ∀ c : Cell, layout.countP (fun r => r.fills c) = if c ∈ cells then 1 else 0 := by
  induction k generalizing cells layout with
  | zero =>
    cases cells with
    | nil =>
      have eq : layout = [] := by simpa [enumerate] using member
      subst layout
      simp
    | cons c cs =>
      simp [enumerate] at member
  | succ k ih =>
    cases cells with
    | nil => simp [enumerate] at member
    | cons c cs =>
      simp only [enumerate, List.mem_flatMap] at member
      obtain ⟨r, allowed, selected⟩ := member
      split at selected
      · rename_i pass
        obtain ⟨tail, mem, eq⟩ := List.mem_map.mp selected
        subst layout
        obtain ⟨size, good, count⟩ := ih _ mem
        refine ⟨by simp [size], ?_, ?_⟩
        · intro tile inLayout
          rcases List.mem_cons.mp inLayout with rfl | ht
          · exact allowed
          · exact good _ ht
        · intro q
          have coveredIn : r.fills q = true → q ∈ c::cs := by
            intro fills
            have inside := (Rectangle.mem_cells r q).mpr fills
            exact List.contains_iff_mem.mp
              (List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 q inside)
          cases fills : r.fills q
          · simpa [List.countP_cons, fills, List.mem_filter] using count q
          · simp [fills, count, List.mem_filter, coveredIn fills]
      · simp at selected

theorem compressedLayout_sound (w h : ℕ) {layout : List Rectangle}
    (mem : layout ∈ compressedLayouts w h) :
    layout.length = 4 ∧ (∀ r ∈ layout, r ∈ candidates w h) ∧
      ∀ c ∈ board w h, layout.countP (fun r => r.fills c) = 1 := by
  have found := (List.mem_filter.mp mem).1
  obtain ⟨size, bounds, cover⟩ := enumerate_sound _ _ _ found
  exact ⟨size, bounds, fun c hc => by simp [cover, hc]⟩

#print axioms compressedLayout_sound

end A387171
