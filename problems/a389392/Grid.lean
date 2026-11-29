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

end A389392
