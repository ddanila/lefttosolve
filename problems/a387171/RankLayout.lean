import LayoutSearch

namespace A387171

open OMA.S_oeis_a387171

def rankRectangle {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) : Rectangle :=
  ⟨(rank (xEdges p) ⟨left (p i), left_mem_xEdges p i⟩).val,
    (rank (yEdges p) ⟨bottom (p i), bottom_mem_yEdges p i⟩).val,
    (rank (xEdges p) ⟨right (p i), right_mem_xEdges hf hc i⟩).val,
    (rank (yEdges p) ⟨top (p i), top_mem_yEdges hf hc i⟩).val⟩

theorem rankRectangle_candidate {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) :
    rankRectangle hf hc i ∈ candidates ((xEdges p).card-1) ((yEdges p).card-1) := by
  apply (mem_candidates _ _ _).mpr
  have xr := (rank (xEdges p) ⟨right (p i), right_mem_xEdges hf hc i⟩).isLt
  have yt := (rank (yEdges p) ⟨top (p i), top_mem_yEdges hf hc i⟩).isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (rank (xEdges p)).strictMono
    change left (p i) < right (p i)
    unfold right
    omega
  · simpa [rankRectangle] using Nat.le_sub_one_of_lt xr
  · apply (rank (yEdges p)).strictMono
    change bottom (p i) < top (p i)
    unfold top
    omega
  · simpa [rankRectangle] using Nat.le_sub_one_of_lt yt

theorem rankRectangle_unique {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p)
    (c : Cell) (inBoard : c ∈ board ((xEdges p).card-1) ((yEdges p).card-1)) :
    ∃! i, (rankRectangle hf hc i).fills c = true := by
  obtain ⟨hx, hy⟩ := (mem_board _ _ _).mp inBoard
  let x : Fin (xEdges p).card := ⟨c.1, by omega⟩
  let y : Fin (yEdges p).card := ⟨c.2, by omega⟩
  obtain ⟨i, fills, unique⟩ := rank_exactCover hf hc x y
    (by dsimp [x]; omega) (by dsimp [y]; omega)
  refine ⟨i, decide_eq_true fills, ?_⟩
  intro j hj
  have test : (rankRectangle hf hc j).fills c = true := hj
  have passes : (rankRectangle hf hc j).left ≤ c.1 ∧ c.1 < (rankRectangle hf hc j).right ∧
      (rankRectangle hf hc j).bottom ≤ c.2 ∧ c.2 < (rankRectangle hf hc j).top :=
    of_decide_eq_true test
  exact unique j passes

theorem rankRectangle_injective {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) :
    Function.Injective (rankRectangle hf hc) := by
  intro i j eq
  let r := rankRectangle hf hc i
  obtain ⟨xl, xr, yb, yt⟩ := (mem_candidates _ _ r).mp (rankRectangle_candidate hf hc i)
  let c : Cell := (r.left, r.bottom)
  have member : c ∈ board ((xEdges p).card-1) ((yEdges p).card-1) :=
    (mem_board _ _ _).mpr ⟨xl.trans_le xr, yb.trans_le yt⟩
  have coversI : (rankRectangle hf hc i).fills c = true := by
    change r.fills c = true
    exact decide_eq_true ⟨le_rfl, xl, le_rfl, yb⟩
  obtain ⟨k, _, equal⟩ := rankRectangle_unique hf hc c member
  have coversJ : (rankRectangle hf hc j).fills c = true := by rw [← eq]; exact coversI
  exact (equal i coversI).trans (equal j coversJ).symm

theorem valid_tiling_in_layouts {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) :
    ∃ layout ∈ compressedLayouts ((xEdges p).card-1) ((yEdges p).card-1),
      layout.toFinset = Finset.univ.image (rankRectangle hf hc) := by
  let rect := rankRectangle hf hc
  have memRect (i : Fin 4) : rect i ∈ Finset.univ.image rect :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  apply compressedLayouts_complete
  · rw [Finset.card_image_of_injective _ (rankRectangle_injective hf hc)]
    simp
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact rankRectangle_candidate hf hc i
  · intro c hc'
    obtain ⟨i, good, unique⟩ := rankRectangle_unique hf hc c hc'
    refine ⟨rect i, ⟨memRect i, good⟩, ?_⟩
    rintro r ⟨mem, fill⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp mem
    exact congrArg rect (unique j fill)
  · intro x hx
    let idx : Fin (xEdges p).card := ⟨x, by omega⟩
    let edge := (rank (xEdges p)).symm idx
    have interior := before_last_edge (fun _ => xEdges_le) idx (by dsimp [idx]; omega)
    rcases Finset.mem_insert.mp edge.property with eq | mem
    · exact (ne_of_lt interior eq).elim
    · obtain ⟨i, _, same⟩ := Finset.mem_image.mp mem
      have ordered : rank (xEdges p) ⟨left (p i), left_mem_xEdges p i⟩ = idx := by
        rw [← (rank (xEdges p)).apply_symm_apply idx]
        congr 1
        exact Subtype.ext same
      exact ⟨rect i, memRect i, congrArg Fin.val ordered⟩
  · intro y hy
    let idx : Fin (yEdges p).card := ⟨y, by omega⟩
    let edge := (rank (yEdges p)).symm idx
    have interior := before_last_edge (fun _ => yEdges_le) idx (by dsimp [idx]; omega)
    rcases Finset.mem_insert.mp edge.property with eq | mem
    · exact (ne_of_lt interior eq).elim
    · obtain ⟨i, _, same⟩ := Finset.mem_image.mp mem
      have ordered : rank (yEdges p) ⟨bottom (p i), bottom_mem_yEdges p i⟩ = idx := by
        rw [← (rank (yEdges p)).apply_symm_apply idx]
        congr 1
        exact Subtype.ext same
      exact ⟨rect i, memRect i, congrArg Fin.val ordered⟩

#print axioms valid_tiling_in_layouts

end A387171
