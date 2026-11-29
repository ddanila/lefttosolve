import OMAStatements.S_oeis_a389392
import Mathlib.Tactic

open OMA.S_oeis_a389392

namespace A389392

private def scale (p : Point) : Point := (3 * p.1, 3 * p.2)

/-- Move a scaled face centroid into a placement's local coordinates. -/
def localPoint (turn : Fin 6) (shift p : Point) : Point :=
  (rotate^[6 - turn.val]) (p.1 - 3 * shift.1, p.2 - 3 * shift.2)

private theorem leftOf_local (turn : Fin 6) (shift a b p : Point) :
    leftOf (scale (place turn shift a)) (scale (place turn shift b)) p ↔
      leftOf (scale a) (scale b) (localPoint turn shift p) := by
  fin_cases turn <;>
    norm_num [leftOf, scale, place, localPoint, rotate, Function.iterate_succ_apply'] <;>
    (constructor <;> intro h <;> nlinarith only [h])

private theorem cover_in_local {b s : ℕ} (hs : 0 < s) (hb : s < b) (p : Point) :
    covers (b, s) 0 (0, 0) p ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 * (s : ℤ) ∧ p.1 + p.2 ≤ 3 * (b : ℤ) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, leftOf]
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hb' : (s : ℤ) < b := by exact_mod_cast hb
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Every placed trapezoid is specified by four linear bounds in its
local triangular-lattice coordinates. -/
theorem covers_iff_local_bounds {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift p : Point) :
    covers (b, s) turn shift p ↔
      let q := localPoint turn shift p
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 3 * (s : ℤ) ∧ q.1 + q.2 ≤ 3 * (b : ℤ) := by
  rw [← cover_in_local hs hb (localPoint turn shift p)]
  unfold covers
  apply forall_congr'
  intro i
  simpa only [scale, place, Fin.val_zero, Function.iterate_zero_apply, add_zero] using
    leftOf_local turn shift (corners (b, s) i) (corners (b, s) (i + 1)) p

/-- Intersection of coordinate and diagonal intervals has an integer
point exactly when the coordinate ranges and attainable sums overlap. -/
theorem integer_region_nonempty (lx ux ly uy lsum usum : ℤ) :
    (∃ x y : ℤ, lx ≤ x ∧ x ≤ ux ∧ ly ≤ y ∧ y ≤ uy ∧
      lsum ≤ x + y ∧ x + y ≤ usum) ↔
    lx ≤ ux ∧ ly ≤ uy ∧ max lsum (lx + ly) ≤ min usum (ux + uy) := by
  constructor
  · rintro ⟨x, y, hx₁, hx₂, hy₁, hy₂, hs₁, hs₂⟩
    omega
  · rintro ⟨hx, hy, hsum⟩
    let total := max lsum (lx + ly)
    let x := max lx (total - uy)
    refine ⟨x, total - x, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp [x, total] <;> omega

/-- For each face orientation, its integer indices range over a triangle. -/
theorem boardFace_iff_index {n : ℕ} {p : Point} :
    BoardFace n p ↔
      ∃ (d : Fin 2) (x y : ℤ), 0 ≤ x ∧ 0 ≤ y ∧
        x + y ≤ (n : ℤ) - d.val - 1 ∧
        p = (3 * x + d.val + 1, 3 * y + d.val + 1) := by
  constructor
  · rintro ⟨x, y, d, rfl, hx, hy, hsum⟩
    refine ⟨d, x, y, by positivity, by positivity, ?_, rfl⟩
    fin_cases d <;> norm_num at hsum ⊢ <;> omega
  · rintro ⟨d, x, y, hx, hy, hsum, rfl⟩
    refine ⟨x.toNat, y.toNat, d, ?_, ?_⟩
    · simp [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
    · unfold inBoard
      fin_cases d <;> norm_num at hsum ⊢ <;> omega

/-- One integer half-plane in the three lattice directions. -/
inductive IndexBound where
  | lowerX (k : ℤ)
  | upperX (k : ℤ)
  | lowerY (k : ℤ)
  | upperY (k : ℤ)
  | lowerSum (k : ℤ)
  | upperSum (k : ℤ)

def IndexBound.holds (x y : ℤ) : IndexBound → Prop
  | .lowerX k => k ≤ x
  | .upperX k => x ≤ k
  | .lowerY k => k ≤ y
  | .upperY k => y ≤ k
  | .lowerSum k => k ≤ x + y
  | .upperSum k => x + y ≤ k

def IndexBound.complement : IndexBound → IndexBound
  | .lowerX k => .upperX (k - 1)
  | .upperX k => .lowerX (k + 1)
  | .lowerY k => .upperY (k - 1)
  | .upperY k => .lowerY (k + 1)
  | .lowerSum k => .upperSum (k - 1)
  | .upperSum k => .lowerSum (k + 1)

theorem IndexBound.complement_iff (bound : IndexBound) (x y : ℤ) :
    bound.complement.holds x y ↔ ¬ bound.holds x y := by
  cases bound <;> simp only [IndexBound.complement, IndexBound.holds] <;> omega

/-- Tile bounds on the unscaled indices of a face of orientation d. -/
def tileIndexBounds (shape : Shape) (turn : Fin 6) (shift : Point) (d : Fin 2) :
    List IndexBound :=
  let u := shift.1
  let v := shift.2
  let b : ℤ := shape.1
  let s : ℤ := shape.2
  let e : ℤ := d.val
  ![[.lowerX u, .lowerY v, .upperY (v + s - 1), .upperSum (u + v + b - e - 1)],
    [.lowerSum (u + v - e), .upperX (u - 1), .lowerX (u - s), .upperY (v + b - 1)],
    [.lowerY v, .upperSum (u + v - e - 1), .lowerSum (u + v - s - e), .lowerX (u - b)],
    [.upperX (u - 1), .upperY (v - 1), .lowerY (v - s), .lowerSum (u + v - b - e)],
    [.upperSum (u + v - e - 1), .lowerX u, .upperX (u + s - 1), .lowerY (v - b)],
    [.upperY (v - 1), .lowerSum (u + v - e), .upperSum (u + v + s - e - 1),
      .upperX (u + b - 1)]] turn

theorem covers_iff_index_bounds {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) (d : Fin 2) (x y : ℤ) :
    covers (b, s) turn shift (3 * x + d.val + 1, 3 * y + d.val + 1) ↔
      ∀ bound ∈ tileIndexBounds (b, s) turn shift d, bound.holds x y := by
  rw [covers_iff_local_bounds hs hb]
  fin_cases turn <;> fin_cases d <;>
    norm_num [localPoint, tileIndexBounds, rotate, Function.iterate_succ_apply',
      List.forall_mem_cons, IndexBound.holds] <;> omega

/-- Bounded intervals for the two indices and their sum. -/
structure IndexRegion where
  lx : ℤ
  ux : ℤ
  ly : ℤ
  uy : ℤ
  lsum : ℤ
  usum : ℤ

def IndexRegion.contains (region : IndexRegion) (x y : ℤ) : Prop :=
  region.lx ≤ x ∧ x ≤ region.ux ∧ region.ly ≤ y ∧ y ≤ region.uy ∧
    region.lsum ≤ x + y ∧ x + y ≤ region.usum

/-- The projected vertex minima and maxima along the three lattice axes. -/
def tileVertexRegion (shape : Shape) (turn : Fin 6) (shift : Point) : IndexRegion :=
  let u := shift.1
  let v := shift.2
  let b : ℤ := shape.1
  let s : ℤ := shape.2
  ![⟨u, u + b, v, v + s, u + v, u + v + b⟩,
    ⟨u - s, u, v, v + b, u + v, u + v + b⟩,
    ⟨u - b, u, v, v + b, u + v - s, u + v⟩,
    ⟨u - b, u, v - s, v, u + v - b, u + v⟩,
    ⟨u, u + s, v - b, v, u + v - b, u + v⟩,
    ⟨u, u + b, v - b, v, u + v, u + v + s⟩] turn

theorem tile_vertices_inBoard_iff {n b s : ℕ} (hb : s ≤ b)
    (turn : Fin 6) (shift : Point) :
    (∀ i, inBoard n (place turn shift (corners (b, s) i))) ↔
      let r := tileVertexRegion (b, s) turn shift
      0 ≤ r.lx ∧ 0 ≤ r.ly ∧ r.usum ≤ n := by
  fin_cases turn <;>
    norm_num [tileVertexRegion, Fin.forall_fin_succ, inBoard, place, corners, rotate,
      Function.iterate_succ_apply'] <;> omega

def tileFaceRegion (shape : Shape) (turn : Fin 6) (shift : Point) (d : Fin 2) :
    IndexRegion :=
  let r := tileVertexRegion shape turn shift
  ⟨r.lx, r.ux - 1, r.ly, r.uy - 1, r.lsum - d.val, r.usum - d.val - 1⟩

theorem covers_iff_face_region {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) (d : Fin 2) (x y : ℤ) :
    covers (b, s) turn shift (3 * x + d.val + 1, 3 * y + d.val + 1) ↔
      (tileFaceRegion (b, s) turn shift d).contains x y := by
  rw [covers_iff_index_bounds hs hb]
  fin_cases turn <;>
    norm_num [tileFaceRegion, tileVertexRegion, tileIndexBounds, IndexRegion.contains,
      List.forall_mem_cons, IndexBound.holds] <;> omega

def IndexRegion.tighten (region : IndexRegion) : IndexBound → IndexRegion
  | .lowerX k => { region with lx := max region.lx k }
  | .upperX k => { region with ux := min region.ux k }
  | .lowerY k => { region with ly := max region.ly k }
  | .upperY k => { region with uy := min region.uy k }
  | .lowerSum k => { region with lsum := max region.lsum k }
  | .upperSum k => { region with usum := min region.usum k }

theorem IndexRegion.tighten_iff (region : IndexRegion) (bound : IndexBound) (x y : ℤ) :
    (region.tighten bound).contains x y ↔ region.contains x y ∧ bound.holds x y := by
  cases bound <;>
    simp [IndexRegion.tighten, IndexRegion.contains, IndexBound.holds] <;>
    tauto

def IndexRegion.nonempty (r : IndexRegion) : Bool :=
  decide (r.lx ≤ r.ux ∧ r.ly ≤ r.uy ∧ max r.lsum (r.lx + r.ly) ≤ min r.usum (r.ux + r.uy))

/-- The finite intersection test returns true exactly when the constraints
have a common lattice point. -/
theorem index_constraints_feasible (r : IndexRegion) (bounds : List IndexBound) :
    (bounds.foldl IndexRegion.tighten r).nonempty = true ↔
      ∃ x y : ℤ, r.contains x y ∧ ∀ bound ∈ bounds, bound.holds x y := by
  induction bounds generalizing r with
  | nil =>
      simpa [IndexRegion.nonempty, IndexRegion.contains] using
        (integer_region_nonempty r.lx r.ux r.ly r.uy r.lsum r.usum).symm
  | cons bound bounds ih =>
      simp only [List.foldl_cons, ih, IndexRegion.tighten_iff, List.forall_mem_cons, and_assoc]

/-- An uncovered point violates at least one bound from each tile. -/
def uncoveredPatterns : List (List IndexBound) → List (List IndexBound)
  | [] => [[]]
  | tile :: tiles => tile.flatMap fun bound =>
      (uncoveredPatterns tiles).map fun rest => bound.complement :: rest

theorem exists_uncovered_pattern (tiles : List (List IndexBound)) (x y : ℤ) :
    (∃ pattern ∈ uncoveredPatterns tiles, ∀ bound ∈ pattern, bound.holds x y) ↔
      ∀ tile ∈ tiles, ¬ (∀ bound ∈ tile, bound.holds x y) := by
  classical
  induction tiles with
  | nil => simp [uncoveredPatterns]
  | cons tile tiles ih =>
      simp only [uncoveredPatterns, List.mem_flatMap, List.mem_map, List.forall_mem_cons]
      constructor
      · rintro ⟨_, ⟨bound, hbound, rest, hrest, rfl⟩, hpat⟩
        simp only [List.forall_mem_cons] at hpat
        obtain ⟨hfail, hholds⟩ := hpat
        exact ⟨fun hall => (bound.complement_iff x y).mp hfail (hall _ hbound),
          ih.mp ⟨rest, hrest, hholds⟩⟩
      · rintro ⟨hfail, htiles⟩
        push Not at hfail
        obtain ⟨bound, hbound, hnot⟩ := hfail
        obtain ⟨rest, hrest, hholds⟩ := ih.mpr htiles
        refine ⟨bound.complement :: rest, ⟨bound, hbound, rest, hrest, rfl⟩, ?_⟩
        simpa only [List.forall_mem_cons] using
          And.intro ((bound.complement_iff x y).mpr hnot) hholds

/-- Detect a face index left uncovered by any tile in the list. -/
def hasUncoveredIndex (board : IndexRegion) (tiles : List (List IndexBound)) : Bool :=
  (uncoveredPatterns tiles).any fun bounds => (bounds.foldl IndexRegion.tighten board).nonempty

theorem hasUncoveredIndex_iff (board : IndexRegion) (tiles : List (List IndexBound)) :
    hasUncoveredIndex board tiles = true ↔
      ∃ x y : ℤ, board.contains x y ∧
        ∀ tile ∈ tiles, ¬ (∀ bound ∈ tile, bound.holds x y) := by
  simp only [hasUncoveredIndex, List.any_eq_true, index_constraints_feasible,
    ← exists_uncovered_pattern]
  constructor
  · rintro ⟨pattern, hp, x, y, hxy, hpat⟩
    exact ⟨x, y, hxy, pattern, hp, hpat⟩
  · rintro ⟨x, y, hxy, pattern, hp, hpat⟩
    exact ⟨pattern, hp, x, y, hxy, hpat⟩

def boardIndexRegion (n : ℕ) (d : Fin 2) : IndexRegion :=
  ⟨0, n, 0, n, 0, (n : ℤ) - d.val - 1⟩

theorem boardIndexRegion_contains (n : ℕ) (d : Fin 2) (x y : ℤ) :
    (boardIndexRegion n d).contains x y ↔
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ (n : ℤ) - d.val - 1 := by
  unfold boardIndexRegion IndexRegion.contains
  dsimp
  omega

def hasOverlapIndex {count : ℕ} (board : IndexRegion)
    (bounds : Fin count → List IndexBound) : Bool :=
  (List.finRange count).any fun i =>
    (List.finRange count).any fun j =>
      decide (i ≠ j) && ((bounds i ++ bounds j).foldl IndexRegion.tighten board).nonempty

private theorem fold_bounds_contains (board : IndexRegion) (bounds : List IndexBound)
    (x y : ℤ) :
    (bounds.foldl IndexRegion.tighten board).contains x y ↔
      board.contains x y ∧ ∀ b ∈ bounds, b.holds x y := by
  induction bounds generalizing board with
  | nil => simp
  | cons b rest ih =>
      simp only [List.foldl_cons, ih, IndexRegion.tighten_iff, List.forall_mem_cons, and_assoc]

theorem hasOverlapIndex_iff {count : ℕ} (board : IndexRegion)
    (bounds : Fin count → List IndexBound) :
    hasOverlapIndex board bounds = true ↔
      ∃ i j : Fin count, i ≠ j ∧ ∃ x y : ℤ, board.contains x y ∧
        (∀ b ∈ bounds i, b.holds x y) ∧ (∀ b ∈ bounds j, b.holds x y) := by
  simp [hasOverlapIndex, List.any_eq_true, index_constraints_feasible, fold_bounds_contains, and_assoc]

def checkFaceCoverage {count : ℕ} (n : ℕ) (shape : Fin count → Shape)
    (turn : Fin count → Fin 6) (shift : Fin count → Point) : Bool :=
  (List.finRange 2).all fun d =>
    let board := boardIndexRegion n d
    let bounds := fun i => tileIndexBounds (shape i) (turn i) (shift i) d
    !hasUncoveredIndex board ((List.finRange count).map bounds) &&
      !hasOverlapIndex board bounds

/-- The finite test is equivalent to exact-once face coverage. -/
theorem checkFaceCoverage_iff {n count : ℕ} {shape : Fin count → Shape}
    {turn : Fin count → Fin 6} {shift : Fin count → Point}
    (hshape : ∀ i, 0 < (shape i).2 ∧ (shape i).2 < (shape i).1) :
    checkFaceCoverage n shape turn shift = true ↔
      ∀ p, BoardFace n p → ∃! i, covers (shape i) (turn i) (shift i) p := by
  classical
  let bounded (d : Fin 2) (x y : ℤ) (i : Fin count) :=
    ∀ b ∈ tileIndexBounds (shape i) (turn i) (shift i) d, b.holds x y
  have hcover (d : Fin 2) (x y : ℤ) (i : Fin count) :
      covers (shape i) (turn i) (shift i) (3 * x + d.val + 1, 3 * y + d.val + 1) ↔
        bounded d x y i :=
    covers_iff_index_bounds (hshape i).1 (hshape i).2 _ _ _ _ _
  have htest : checkFaceCoverage n shape turn shift = true ↔
      ∀ d : Fin 2,
        (¬ ∃ x y : ℤ, (boardIndexRegion n d).contains x y ∧ ∀ i, ¬ bounded d x y i) ∧
        (¬ ∃ i j : Fin count, i ≠ j ∧ ∃ x y : ℤ, (boardIndexRegion n d).contains x y ∧
          bounded d x y i ∧ bounded d x y j) := by
    simp [checkFaceCoverage, List.all_eq_true,
      ← Bool.not_eq_true, hasUncoveredIndex_iff, hasOverlapIndex_iff, bounded]
  rw [htest]
  constructor
  · intro h p hp
    obtain ⟨d, x, y, hx, hy, hsum, rfl⟩ := boardFace_iff_index.mp hp
    have hboard := (boardIndexRegion_contains n d x y).mpr ⟨hx, hy, hsum⟩
    obtain ⟨i, hi⟩ : ∃ i, bounded d x y i := by
      by_contra! he
      exact (h d).1 ⟨x, y, hboard, he⟩
    refine ⟨i, (hcover d x y i).mpr hi, ?_⟩
    intro j hj
    by_contra hne
    exact (h d).2 ⟨j, i, hne, x, y, hboard, (hcover d x y j).mp hj, hi⟩
  · intro h d
    have hb (x y : ℤ) (hxy : (boardIndexRegion n d).contains x y) :
        BoardFace n (3 * x + d.val + 1, 3 * y + d.val + 1) := by
      obtain ⟨hx, hy, hsum⟩ := (boardIndexRegion_contains n d x y).mp hxy
      exact boardFace_iff_index.mpr ⟨d, x, y, hx, hy, hsum, rfl⟩
    constructor
    · rintro ⟨x, y, hxy, hnone⟩
      obtain ⟨i, hi, _⟩ := h _ (hb x y hxy)
      exact hnone i ((hcover d x y i).mp hi)
    · rintro ⟨i, j, hne, x, y, hxy, hi, hj⟩
      obtain ⟨k, _, huniq⟩ := h _ (hb x y hxy)
      exact hne ((huniq i ((hcover d x y i).mpr hi)).trans
        (huniq j ((hcover d x y j).mpr hj)).symm)

/-- An upper corner tile has its base on the vertical or diagonal side. -/
theorem top_corner_placement {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1)) :
    (turn.val = 4 ∧ shift = (0, (n : ℤ))) ∨
      (turn.val = 2 ∧ shift = ((b : ℤ), (n : ℤ) - b)) := by
  obtain ⟨u, v⟩ := shift
  have hvertex := (tile_vertices_inBoard_iff hb.le turn (u, v)).mp hi
  have hface := (covers_iff_face_region hs hb turn (u, v) 0 0 (n - 1)).mp
    (by simpa using hc)
  fin_cases turn <;>
    norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hvertex hface ⊢ <;>
    omega

/-- A lower-right corner tile has its base on the horizontal or diagonal side. -/
theorem right_corner_placement {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (3 * ((n : ℤ) - 1) + 1, 1)) :
    (turn.val = 2 ∧ shift = ((n : ℤ), 0)) ∨
      (turn.val = 0 ∧ shift = ((n : ℤ) - b, 0)) := by
  obtain ⟨u, v⟩ := shift
  have hvertex := (tile_vertices_inBoard_iff hb.le turn (u, v)).mp hi
  have hface := (covers_iff_face_region hs hb turn (u, v) 0 (n - 1) 0).mp
    (by simpa using hc)
  fin_cases turn <;>
    norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hvertex hface ⊢ <;>
    omega

/-- A tile shared by any two board corners spans a full side. -/
theorem two_corner_faces_imply_full_base {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc :
      let A := covers (b, s) turn shift (1, 1)
      let B := covers (b, s) turn shift (3 * ((n : ℤ) - 1) + 1, 1)
      let C := covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1)
      (A ∧ B) ∨ (B ∧ C) ∨ (C ∧ A)) :
    b = n := by
  let r := tileFaceRegion (b, s) turn shift 0
  have hvertex := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  have origin : covers (b, s) turn shift (1, 1) ↔ r.contains 0 0 := by
    simpa using covers_iff_face_region hs hb turn shift 0 0 0
  have right : covers (b, s) turn shift (3 * ((n : ℤ) - 1) + 1, 1) ↔
      r.contains (n - 1) 0 := by
    simpa using covers_iff_face_region hs hb turn shift 0 (n - 1) 0
  have top : covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1) ↔
      r.contains 0 (n - 1) := by
    simpa using covers_iff_face_region hs hb turn shift 0 0 (n - 1)
  dsimp only at hc
  rw [origin, right, top] at hc
  fin_cases turn <;>
    norm_num [r, tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hvertex hc <;>
    omega

/-- A corner tile with a shorter base cannot cover any unit face along
the opposite board side. -/
theorem corner_tile_avoids_opposite_side {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (hshort : b < n) (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i))) (x y : ℤ) :
    let owns (u v : ℤ) := covers (b, s) turn shift (3 * u + 1, 3 * v + 1)
    (owns 0 0 → x + y = (n : ℤ) - 1 → ¬ owns x y) ∧
    (owns (n - 1) 0 → ¬ owns 0 y) ∧
    (owns 0 (n - 1) → ¬ owns x 0) := by
  let region := tileFaceRegion (b, s) turn shift 0
  have owns_iff (u v : ℤ) :
      covers (b, s) turn shift (3 * u + 1, 3 * v + 1) ↔ region.contains u v := by
    simpa using covers_iff_face_region hs hb turn shift 0 u v
  have hvertex := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  dsimp only
  simp only [owns_iff]
  fin_cases turn <;>
    norm_num [region, tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hvertex ⊢ <;>
    omega

/-- A tile covering both incident sides and missing their common corner
cuts off identical face intervals on those sides. -/
theorem two_incident_side_contacts {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hcorner : ¬ covers (b, s) turn shift (1, 1))
    (x y : ℤ) (hx : covers (b, s) turn shift (3 * x + 1, 1))
    (hy : covers (b, s) turn shift (1, 3 * y + 1)) :
    turn.val = 2 ∧ shift = ((b : ℤ), 0) ∧
      ∀ z : ℤ,
        (covers (b, s) turn shift (3 * z + 1, 1) ↔ (b : ℤ) - s ≤ z ∧ z < b) ∧
        (covers (b, s) turn shift (1, 3 * z + 1) ↔ (b : ℤ) - s ≤ z ∧ z < b) := by
  obtain ⟨u, v⟩ := shift
  let region := tileFaceRegion (b, s) turn (u, v) 0
  have owns (a c : ℤ) :
      covers (b, s) turn (u, v) (3 * a + 1, 3 * c + 1) ↔ region.contains a c := by
    simpa using covers_iff_face_region hs hb turn (u, v) 0 a c
  have hvertex := (tile_vertices_inBoard_iff hb.le turn (u, v)).mp hi
  have hzero : ¬ region.contains 0 0 := by simpa [← owns] using hcorner
  have hleft : region.contains 0 y := by simpa [← owns] using hy
  have hbottom : region.contains x 0 := by simpa [← owns] using hx
  have hbottom_iff (z : ℤ) :
      covers (b, s) turn (u, v) (3 * z + 1, 1) ↔ region.contains z 0 := by
    simpa using owns z 0
  have hleft_iff (z : ℤ) :
      covers (b, s) turn (u, v) (1, 3 * z + 1) ↔ region.contains 0 z := by
    simpa using owns 0 z
  simp only [hbottom_iff, hleft_iff]
  fin_cases turn <;>
    norm_num [region, tileFaceRegion, tileVertexRegion, IndexRegion.contains]
      at hvertex hzero hleft hbottom ⊢
  all_goals first | exact False.elim (by omega) | skip
  refine ⟨⟨by omega, by omega⟩, fun z => ⟨?_, ?_⟩⟩ <;> omega

def exactlyOneOfThree (A B C : Prop) : Prop :=
  (A ∧ ¬ B ∧ ¬ C) ∨ (B ∧ ¬ A ∧ ¬ C) ∨ (C ∧ ¬ A ∧ ¬ B)

/-- In a disjoint, exhaustive cover of a side by a prefix, a nonempty
middle interval and a suffix, the middle starts at the prefix length. -/
theorem middle_interval_starts_after_prefix (n prefixEnd suffixStart lo hi : ℤ)
    (hprefixNonneg : 0 ≤ prefixEnd) (hlo : 0 ≤ lo) (hhi : lo < hi) (hn : hi ≤ n)
    (hcover : ∀ x : ℤ, 0 ≤ x → x < n →
      exactlyOneOfThree (x < prefixEnd) (lo ≤ x ∧ x < hi) (suffixStart ≤ x)) :
    lo = prefixEnd := by
  have hstart := hcover lo hlo (by omega)
  unfold exactlyOneOfThree at hstart
  have hp : prefixEnd ≤ lo := by omega
  have hs : lo < suffixStart := by omega
  have hprefix := hcover prefixEnd (by omega) (by omega)
  unfold exactlyOneOfThree at hprefix
  omega

/-- An origin tile covers unequal prefixes along the two incident sides. -/
theorem origin_tile_prefixes {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hcorner : covers (b, s) turn shift (1, 1)) :
    ∃ bottom left : ℕ, bottom ≠ left ∧
      ∀ z : ℤ, 0 ≤ z →
        (covers (b, s) turn shift (3 * z + 1, 1) ↔ z < bottom) ∧
        (covers (b, s) turn shift (1, 3 * z + 1) ↔ z < left) := by
  let region := tileFaceRegion (b, s) turn shift 0
  have hvertex := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  have hface (x y : ℤ) :
      covers (b, s) turn shift (3 * x + 1, 3 * y + 1) ↔ region.contains x y := by
    simpa using covers_iff_face_region hs hb turn shift 0 x y
  have hzero : region.contains 0 0 := (hface 0 0).mp (by simpa using hcorner)
  have hbottom (z : ℤ) : covers (b, s) turn shift (3 * z + 1, 1) ↔
      region.contains z 0 := by simpa using hface z 0
  have hleft (z : ℤ) : covers (b, s) turn shift (1, 3 * z + 1) ↔
      region.contains 0 z := by simpa using hface 0 z
  simp only [hbottom, hleft]
  fin_cases turn <;>
    norm_num [region, tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hvertex hzero ⊢
  all_goals first | exact False.elim (by omega) | skip
  · refine ⟨b, s, by omega, fun z hz => ⟨?_, ?_⟩⟩ <;> omega
  · refine ⟨s, b, by omega, fun z hz => ⟨?_, ?_⟩⟩ <;> omega

/-- In a cover where the tiles at the other two corners give suffixes,
a fourth tile cannot fill gaps on both sides incident to the origin. -/
theorem origin_two_gaps_impossible {n b s B S : ℕ}
    (hs : 0 < s) (hb : s < b) (hS : 0 < S) (hB : S < B) (hBn : B ≤ n)
    (turn fourthTurn : Fin 6) (shift fourthShift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hfourth : ∀ i, inBoard n (place fourthTurn fourthShift (corners (B, S) i)))
    (hcorner : covers (b, s) turn shift (1, 1))
    (hnot : ¬ covers (B, S) fourthTurn fourthShift (1, 1))
    (bottomSuffix leftSuffix : ℤ)
    (hbottom : ∀ z : ℤ, 0 ≤ z → z < n → exactlyOneOfThree
      (covers (b, s) turn shift (3 * z + 1, 1))
      (covers (B, S) fourthTurn fourthShift (3 * z + 1, 1))
      (bottomSuffix ≤ z))
    (hleft : ∀ z : ℤ, 0 ≤ z → z < n → exactlyOneOfThree
      (covers (b, s) turn shift (1, 3 * z + 1))
      (covers (B, S) fourthTurn fourthShift (1, 3 * z + 1))
      (leftSuffix ≤ z)) :
    ¬ ((∃ x : ℤ, covers (B, S) fourthTurn fourthShift (3 * x + 1, 1)) ∧
       (∃ y : ℤ, covers (B, S) fourthTurn fourthShift (1, 3 * y + 1))) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  obtain ⟨bottom, left, hne, hprefix⟩ := origin_tile_prefixes hs hb turn shift hi hcorner
  obtain ⟨_, _, hgap⟩ :=
    two_incident_side_contacts hS hB fourthTurn fourthShift hfourth hnot x y hx hy
  have hstartBottom := middle_interval_starts_after_prefix n bottom bottomSuffix
    ((B : ℤ) - S) B (by positivity) (by omega) (by omega) (by omega) (by
      intro z hz hn
      simpa only [← (hprefix z hz).1, ← (hgap z).1] using hbottom z hz hn)
  have hstartLeft := middle_interval_starts_after_prefix n left leftSuffix
    ((B : ℤ) - S) B (by positivity) (by omega) (by omega) (by omega) (by
      intro z hz hn
      simpa only [← (hprefix z hz).2, ← (hgap z).2] using hleft z hz hn)
  exact hne (by omega)

/-- Right-corner coverage of the bottom side is a suffix whose length
is either the long base or the leg. -/
theorem right_corner_bottom_suffix {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (3 * ((n : ℤ) - 1) + 1, 1)) :
    ∃ start : ℤ, ∀ z : ℤ, z < n →
      (covers (b, s) turn shift (3 * z + 1, 1) ↔ start ≤ z) := by
  rcases right_corner_placement hs hb turn shift hi hc with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
  · have he : turn = 2 := Fin.ext hr
    subst turn
    refine ⟨(n : ℤ) - s, fun z hz => ?_⟩
    simpa only [mul_zero, zero_add, Fin.val_zero, Nat.cast_zero, add_zero] using
      (covers_iff_face_region hs hb 2 (n, 0) 0 z 0).trans
        (by
          have hreg : tileFaceRegion (b, s) 2 (n, 0) 0 =
              ⟨(n : ℤ) - b, (n : ℤ) - 1, 0, 0 + (b : ℤ) - 1,
                (n : ℤ) + 0 - s - (0 : Fin 2).val, (n : ℤ) + 0 - (0 : Fin 2).val - 1⟩ := rfl
          rw [hreg]
          unfold IndexRegion.contains
          norm_num
          omega)
  · have he : turn = 0 := Fin.ext hr
    subst turn
    refine ⟨(n : ℤ) - b, fun z hz => ?_⟩
    simpa only [mul_zero, zero_add, Fin.val_zero, Nat.cast_zero, add_zero] using
      (covers_iff_face_region hs hb 0 ((n : ℤ) - b, 0) 0 z 0).trans
        (by norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains]; omega)

/-- Top-corner coverage of the left side is a suffix. -/
theorem top_corner_left_suffix {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1)) :
    ∃ start : ℤ, ∀ z : ℤ, z < n →
      (covers (b, s) turn shift (1, 3 * z + 1) ↔ start ≤ z) := by
  let region := tileFaceRegion (b, s) turn shift 0
  have hleft (z : ℤ) :
      covers (b, s) turn shift (1, 3 * z + 1) ↔ region.contains 0 z := by
    simpa using covers_iff_face_region hs hb turn shift 0 0 z
  have hcorner := (hleft (n - 1)).mp hc
  have hvertex := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  simp only [hleft]
  fin_cases turn <;>
    norm_num [region, tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hcorner hvertex ⊢
  all_goals first | exact False.elim (by omega) | skip
  · exact ⟨(n : ℤ) - s, fun z hz => by omega⟩
  · exact ⟨(n : ℤ) - b, fun z hz => by omega⟩

private theorem boundary_unique_of_four {P : Fin 4 → Prop} (hex : ∃! j, P j) :
    (¬ P 2 → exactlyOneOfThree (P 0) (P 3) (P 1)) ∧
    (¬ P 1 → exactlyOneOfThree (P 0) (P 3) (P 2)) := by
  simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at hex
  unfold exactlyOneOfThree
  tauto

/-- For any exact four-tile cover with no full-side tile, index the
three corner tiles first. The fourth cannot meet both origin sides. -/
theorem indexed_no_two_origin_sides {n : ℕ} {shape : Fin 4 → Shape}
    {turn : Fin 4 → Fin 6} {shift : Fin 4 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p)
    (hzero : covers (shape 0) (turn 0) (shift 0) (1, 1))
    (hright : covers (shape 1) (turn 1) (shift 1) (3 * ((n : ℤ) - 1) + 1, 1))
    (htop : covers (shape 2) (turn 2) (shift 2) (1, 3 * ((n : ℤ) - 1) + 1)) :
    ¬ ((∃ x : ℤ, covers (shape 3) (turn 3) (shift 3) (3 * x + 1, 1)) ∧
       (∃ y : ℤ, covers (shape 3) (turn 3) (shift 3) (1, 3 * y + 1))) := by
  have bottomFace (z : ℤ) (hz : 0 ≤ z) (hn : z < n) : BoardFace n (3 * z + 1, 1) :=
    boardFace_iff_index.mpr ⟨0, z, 0, hz, by omega, by simp; omega, by simp⟩
  have leftFace (z : ℤ) (hz : 0 ≤ z) (hn : z < n) : BoardFace n (1, 3 * z + 1) :=
    boardFace_iff_index.mpr ⟨0, 0, z, by omega, hz, by simp; omega, by simp⟩
  have hn : (0 : ℤ) < n := by have := (hshape 0).2.2; omega
  have hnot : ¬ covers (shape 3) (turn 3) (shift 3) (1, 1) := by
    intro h
    obtain ⟨j, _, hj⟩ := hcover _ (bottomFace 0 (by omega) hn)
    exact (by decide : (0 : Fin 4) ≠ 3) ((hj 0 hzero).trans (hj 3 h).symm)
  obtain ⟨bottom, hb⟩ :=
    right_corner_bottom_suffix (hshape 1).1 (hshape 1).2.1 (turn 1) (shift 1) (hin 1) hright
  obtain ⟨left, hl⟩ :=
    top_corner_left_suffix (hshape 2).1 (hshape 2).2.1 (turn 2) (shift 2) (hin 2) htop
  apply origin_two_gaps_impossible (hshape 0).1 (hshape 0).2.1 (hshape 3).1 (hshape 3).2.1
    (hshape 3).2.2.le (turn 0) (turn 3) (shift 0) (shift 3) (hin 0) (hin 3)
    hzero hnot bottom left
  · intro z hz hn
    have haway := (corner_tile_avoids_opposite_side (hshape 2).1 (hshape 2).2.1
      (hshape 2).2.2 (turn 2) (shift 2) (hin 2) z 0).2.2 (by simpa using htop)
    simpa only [← hb z hn] using
      (boundary_unique_of_four (hcover _ (bottomFace z hz hn))).1 (by simpa using haway)
  · intro z hz hn
    have haway := (corner_tile_avoids_opposite_side (hshape 1).1 (hshape 1).2.1
      (hshape 1).2.2 (turn 1) (shift 1) (hin 1) 0 z).2.1 (by simpa using hright)
    simpa only [← hl z hn] using
      (boundary_unique_of_four (hcover _ (leftFace z hz hn))).2 (by simpa using haway)

end A389392
