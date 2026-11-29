import Grid
import ThreeTiles

open OMA.S_oeis_a389392

namespace A389392

/-- A lattice face covered by a contained trapezoid belongs to the board. -/
theorem covered_index_in_board {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hin : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (d : Fin 2) (x y : ℤ)
    (hc : covers (b, s) turn shift (3 * x + d.val + 1, 3 * y + d.val + 1)) :
    BoardFace n (3 * x + d.val + 1, 3 * y + d.val + 1) := by
  have hv := (tile_vertices_inBoard_iff hb.le turn shift).mp hin
  have hf := (covers_iff_face_region hs hb turn shift d x y).mp hc
  unfold IndexRegion.contains tileFaceRegion at hf
  dsimp only at hv hf
  exact boardFace_iff_index.mpr ⟨d, x, y, by omega, by omega, by omega, rfl⟩

/-- The portion left uncovered by the three cyclic regions is one
of two oppositely oriented triangles, according to the diagonal cut. -/
theorem cyclic_uncovered_regions (h k c : ℤ) (d : Fin 2) (x y : ℤ) :
    (¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
      (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y))) ↔
      (h ≤ x ∧ k ≤ y ∧ x + y ≤ c - d.val - 1) ∨
      (x < h ∧ y < k ∧ c - d.val ≤ x + y) := by
  omega

/-- Above the center threshold, translation identifies the gap with
the board faces of a smaller upright triangle. -/
theorem upright_gap_as_board {h k c : ℤ} (hcut : h + k ≤ c)
    (d : Fin 2) (x y : ℤ) :
    (¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
      (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y))) ↔
      (boardIndexRegion (c - h - k).toNat d).contains (x - h) (y - k) := by
  rw [cyclic_uncovered_regions, boardIndexRegion_contains]
  have hs : 0 ≤ c - h - k := by omega
  rw [Int.toNat_of_nonneg hs]
  omega

def oppositeFaceOrientation (d : Fin 2) : Fin 2 := ⟨1 - d.val, by omega⟩

/-- Below the center threshold, central reflection and an orientation
swap identify the gap with a smaller upright board. -/
theorem inverted_gap_as_board {h k c : ℤ} (hcut : c ≤ h + k)
    (d : Fin 2) (x y : ℤ) :
    (¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
      (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y))) ↔
      (boardIndexRegion (h + k - c).toNat (oppositeFaceOrientation d)).contains
        (h - x - 1) (k - y - 1) := by
  rw [cyclic_uncovered_regions, boardIndexRegion_contains]
  have hs : 0 ≤ h + k - c := by omega
  rw [Int.toNat_of_nonneg hs]
  fin_cases d <;> norm_num [oppositeFaceOrientation] <;> omega

/-- Each board-containment bound is witnessed by an actual tile face.
Both orientations are needed at the extremal rows. -/
theorem vertex_bounds_have_face_witnesses {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) :
    let r := tileVertexRegion (b, s) turn shift
    (∃ (d : Fin 2) (y : ℤ), (tileFaceRegion (b, s) turn shift d).contains r.lx y) ∧
    (∃ (d : Fin 2) (x : ℤ), (tileFaceRegion (b, s) turn shift d).contains x r.ly) ∧
    (∃ (d : Fin 2) (x y : ℤ), (tileFaceRegion (b, s) turn shift d).contains x y ∧
      x + y = r.usum - d.val - 1) := by
  let u := shift.1
  let v := shift.2
  fin_cases turn
  · refine ⟨⟨0, v, ?_⟩, ⟨0, u, ?_⟩, ⟨0, u + b - 1, v, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega
  · refine ⟨⟨0, v + s, ?_⟩, ⟨1, u - 1, ?_⟩, ⟨1, u - 1, v + b - 1, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega
  · refine ⟨⟨0, v + b - s, ?_⟩, ⟨0, u - s, ?_⟩, ⟨0, u - 1, v, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega
  · refine ⟨⟨1, v - 1, ?_⟩, ⟨0, u - b + s, ?_⟩, ⟨1, u - 1, v - 1, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega
  · refine ⟨⟨0, v - b, ?_⟩, ⟨0, u, ?_⟩, ⟨0, u, v - 1, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega
  · refine ⟨⟨1, v - 1, ?_⟩, ⟨1, u + b - 1, ?_⟩, ⟨0, u + s, v - 1, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega

/-- A tile all of whose faces lie in the board also has all vertices
in the board. -/
theorem face_containment_implies_vertices {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (h : ∀ (d : Fin 2) (x y : ℤ), (tileFaceRegion (b, s) turn shift d).contains x y →
      (boardIndexRegion n d).contains x y) :
    ∀ i, inBoard n (place turn shift (corners (b, s) i)) := by
  obtain ⟨⟨d₁, y₁, h₁⟩, ⟨d₂, x₂, h₂⟩, ⟨d₃, x₃, y₃, h₃, he⟩⟩ :=
    vertex_bounds_have_face_witnesses hs hb turn shift
  apply (tile_vertices_inBoard_iff hb.le turn shift).mpr
  have hx := (boardIndexRegion_contains _ _ _ _).mp (h d₁ _ _ h₁)
  have hy := (boardIndexRegion_contains _ _ _ _).mp (h d₂ _ _ h₂)
  have hz := (boardIndexRegion_contains _ _ _ _).mp (h d₃ _ _ h₃)
  exact ⟨hx.1, hy.2.1, by omega⟩

/-- A trapezoid cannot have exactly the faces of a positive triangle,
even if containment was only stated in terms of faces. -/
theorem no_tile_has_triangle_faces {n b s : ℕ} (hn : 0 < n) (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (h : ∀ (d : Fin 2) (x y : ℤ),
      (tileFaceRegion (b, s) turn shift d).contains x y ↔
      (boardIndexRegion n d).contains x y) : False := by
  have hin := face_containment_implies_vertices hs hb turn shift (fun d x y => (h d x y).mp)
  have owns (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y ≤ (n : ℤ) - 1) :
      covers (b, s) turn shift (3 * x + 1, 3 * y + 1) := by
    have hi := (boardIndexRegion_contains n 0 x y).mpr ⟨hx, hy, by simpa using hsum⟩
    simpa using (covers_iff_face_region hs hb turn shift 0 x y).mpr ((h 0 x y).mpr hi)
  apply tile_cannot_cover_three_corners hs hb turn shift hin
  · simpa using owns 0 0 (by omega) (by omega) (by omega)
  · simpa using owns ((n : ℤ) - 1) 0 (by omega) (by omega) (by omega)
  · simpa using owns 0 ((n : ℤ) - 1) (by omega) (by omega) (by omega)

private theorem translate_face_region (shape : Shape) (turn : Fin 6) (shift : Point)
    (d : Fin 2) (x y h k : ℤ) :
    (tileFaceRegion shape turn shift d).contains x y ↔
      (tileFaceRegion shape turn (shift.1 - h, shift.2 - k) d).contains (x - h) (y - k) := by
  fin_cases turn <;>
    norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains] <;> omega

/-- A nonempty upright gap between the three cyclic regions cannot
be filled exactly by one trapezoid. -/
theorem upright_cyclic_gap_not_tile {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) {h k c : ℤ} (hgap : h + k < c)
    (he : ∀ (d : Fin 2) (x y : ℤ),
      (tileFaceRegion (b, s) turn shift d).contains x y ↔
      ¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
        (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y))) : False := by
  apply no_tile_has_triangle_faces (n := (c - h - k).toNat) (by omega) hs hb
    turn (shift.1 - h, shift.2 - k)
  intro d x y
  have ht := translate_face_region (b, s) turn shift d (x + h) (y + k) h k
  have hboard := upright_gap_as_board hgap.le d (x + h) (y + k)
  simpa only [add_sub_cancel_right] using ht.symm.trans ((he d _ _).trans hboard)

private theorem invert_face_region (shape : Shape) (turn : Fin 6) (shift : Point)
    (d : Fin 2) (x y h k : ℤ) :
    (tileFaceRegion shape turn shift d).contains x y ↔
      (tileFaceRegion shape (turn + 3) (h - shift.1, k - shift.2)
        (oppositeFaceOrientation d)).contains (h - x - 1) (k - y - 1) := by
  fin_cases turn <;> fin_cases d <;>
    norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains,
      oppositeFaceOrientation, Fin.add_def, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> omega

/-- A nonempty inverted gap between the three cyclic regions cannot
be filled exactly by one trapezoid. -/
theorem inverted_cyclic_gap_not_tile {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) {h k c : ℤ} (hgap : c < h + k)
    (he : ∀ (d : Fin 2) (x y : ℤ),
      (tileFaceRegion (b, s) turn shift d).contains x y ↔
      ¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
        (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y))) : False := by
  apply no_tile_has_triangle_faces (n := (h + k - c).toNat) (by omega) hs hb
    (turn + 3) (h - shift.1, k - shift.2)
  intro d x y
  let e := oppositeFaceOrientation d
  have he' : oppositeFaceOrientation e = d := by fin_cases d <;> decide
  have hx : h - (h - x - 1) - 1 = x := by omega
  have hy : k - (k - y - 1) - 1 = y := by omega
  have ht := invert_face_region (b, s) turn shift e (h - x - 1) (k - y - 1) h k
  have hboard := inverted_gap_as_board hgap.le e (h - x - 1) (k - y - 1)
  simpa only [he', hx, hy] using ht.symm.trans ((he e _ _).trans hboard)

/-- Under the cyclic side-length conditions, no fourth trapezoid can
occupy precisely the uncovered board faces of the three corner regions. -/
theorem cyclic_interior_gap_not_tile {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hin : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    {h k c : ℤ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hhc : h < c) (hkc : k < c)
    (hcn : c < n) (hkn : h + k < n)
    (he : ∀ (d : Fin 2) (x y : ℤ), (boardIndexRegion n d).contains x y →
      ((tileFaceRegion (b, s) turn shift d).contains x y ↔
      ¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
        (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y)))) : False := by
  classical
  have he' (d : Fin 2) (x y : ℤ) :
      (tileFaceRegion (b, s) turn shift d).contains x y ↔
      ¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
        (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y)) := by
    by_cases hboard : (boardIndexRegion n d).contains x y
    · exact he d x y hboard
    · have hnot : ¬ (tileFaceRegion (b, s) turn shift d).contains x y := by
        intro htile
        have hv := (tile_vertices_inBoard_iff hb.le turn shift).mp hin
        unfold IndexRegion.contains tileFaceRegion at htile
        dsimp only at htile hv
        exact hboard ((boardIndexRegion_contains _ _ _ _).mpr (by omega))
      rw [cyclic_uncovered_regions, iff_false_left hnot]
      rw [boardIndexRegion_contains] at hboard
      omega
  rcases lt_trichotomy c (h + k) with hlt | heq | hgt
  · exact inverted_cyclic_gap_not_tile hs hb turn shift hlt he'
  · obtain ⟨⟨d, y, hy⟩, _, _⟩ := vertex_bounds_have_face_witnesses hs hb turn shift
    have hgap := (he' d _ y).mp hy
    rw [cyclic_uncovered_regions] at hgap
    omega
  · exact upright_cyclic_gap_not_tile hs hb turn shift hgt he'

end A389392
