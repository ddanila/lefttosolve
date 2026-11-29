import Compression
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases

namespace A387171

abbrev Cell := ℕ × ℕ

structure Rectangle where
  left : ℕ
  bottom : ℕ
  right : ℕ
  top : ℕ
  deriving DecidableEq

def Rectangle.fills (r : Rectangle) (c : Cell) : Bool :=
  decide (r.left ≤ c.1 ∧ c.1 < r.right ∧ r.bottom ≤ c.2 ∧ c.2 < r.top)

def board (w h : ℕ) : List Cell :=
  (List.range w).flatMap fun x => (List.range h).map fun y => (x, y)

def Rectangle.cells (r : Rectangle) : List Cell :=
  (board r.right r.top).filter r.fills

theorem mem_board (w h : ℕ) (c : Cell) : c ∈ board w h ↔ c.1 < w ∧ c.2 < h := by
  rcases c with ⟨x, y⟩
  simp [board, List.mem_flatMap, List.mem_map]

theorem Rectangle.mem_cells (r : Rectangle) (c : Cell) :
    c ∈ r.cells ↔ r.fills c = true := by
  rw [Rectangle.cells, List.mem_filter, mem_board]
  constructor
  · exact And.right
  · intro h
    have bounds := of_decide_eq_true h
    exact ⟨⟨bounds.2.1, bounds.2.2.2⟩, h⟩

def candidates (w h : ℕ) : List Rectangle :=
  (board w h).flatMap fun (x, y) =>
    (board w h).filterMap fun (r, t) =>
      if x ≤ r ∧ y ≤ t then some ⟨x, y, r+1, t+1⟩ else none

theorem mem_candidates (w h : ℕ) (r : Rectangle) :
    r ∈ candidates w h ↔ r.left < r.right ∧ r.right ≤ w ∧
      r.bottom < r.top ∧ r.top ≤ h := by
  constructor
  · intro mem
    obtain ⟨⟨x, y⟩, _, found⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨u, v⟩, edge, eq⟩ := List.mem_filterMap.mp found
    have bounds := (mem_board _ _ _).mp edge
    change (if x ≤ u ∧ y ≤ v then some (⟨x, y, u+1, v+1⟩ : Rectangle) else none) =
      some r at eq
    by_cases ordered : x ≤ u ∧ y ≤ v
    · rw [if_pos ordered] at eq
      have same := Option.some.inj eq
      subst r
      change u < w ∧ v < h at bounds
      change x < u+1 ∧ u+1 ≤ w ∧ y < v+1 ∧ v+1 ≤ h
      omega
    · simp [ordered] at eq
  · rintro ⟨xlt, xle, ylt, yle⟩
    apply List.mem_flatMap.mpr
    refine ⟨(r.left, r.bottom), (mem_board _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨(r.right-1, r.top-1), (mem_board _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
    have xr : r.right-1+1 = r.right := by omega
    have yt : r.top-1+1 = r.top := by omega
    simp [show r.left ≤ r.right-1 by omega, show r.bottom ≤ r.top-1 by omega, xr, yt]

theorem candidate_nonempty (w h : ℕ) (r : Rectangle) (mem : r ∈ candidates w h) :
    r.cells ≠ [] := by
  obtain ⟨xlt, _, ylt, _⟩ := (mem_candidates w h r).mp mem
  have corner : (r.left, r.bottom) ∈ r.cells := by
    apply (Rectangle.mem_cells _ _).mpr
    exact decide_eq_true ⟨le_rfl, xlt, le_rfl, ylt⟩
  intro eq
  simp [eq] at corner

def enumerate (tiles : List Rectangle) : ℕ → List Cell → List (List Rectangle)
  | 0, cells => if cells.isEmpty then [[]] else []
  | _+1, [] => []
  | k+1, c :: cs => tiles.flatMap fun tile =>
      if tile.fills c && tile.cells.all (fun q => (c::cs).contains q) then
        (enumerate tiles k ((c::cs).filter fun q => !tile.fills q)).map (tile :: ·)
      else []

theorem enumerate_complete (tiles : List Rectangle) (k : ℕ) (cells : List Cell)
    (target : Finset Rectangle) (size : target.card = k)
    (nonempty : ∀ r ∈ tiles, r.cells ≠ [])
    (available : ∀ r ∈ target, r ∈ tiles)
    (contained : ∀ r ∈ target, ∀ c ∈ r.cells, c ∈ cells)
    (cover : ∀ c ∈ cells, ∃! r, r ∈ target ∧ r.fills c = true) :
    ∃ layout ∈ enumerate tiles k cells, layout.toFinset = target := by
  induction k generalizing target cells with
  | zero =>
    have empty := Finset.card_eq_zero.mp size
    subst target
    cases cells with
    | nil => exact ⟨[], by simp [enumerate], by simp⟩
    | cons c cs =>
      obtain ⟨r, hr, _⟩ := cover c (by simp)
      simpa using hr.1
  | succ k ih =>
    cases cells with
    | nil =>
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < target.card)
      obtain ⟨a, _, eq⟩ := List.exists_cons_of_ne_nil (nonempty r (available r hr))
      have mem : a ∈ r.cells := by rw [eq]; simp
      simpa using contained r hr a mem
    | cons c cs =>
      obtain ⟨r, ⟨hr, coversHead⟩, _⟩ := cover c (by simp)
      let rest := (c::cs).filter fun q => !r.fills q
      have erasedSize : (target.erase r).card = k := by
        have h := Finset.card_erase_add_one hr
        omega
      have inOriginal (a : Rectangle) (ha : a ∈ target.erase r) : a ∈ target :=
        Finset.mem_of_mem_erase ha
      have pass : (r.fills c && r.cells.all (fun q => (c::cs).contains q)) = true := by
        simp only [Bool.and_eq_true, coversHead, true_and, List.all_eq_true]
        exact fun q hq => List.contains_iff_mem.mpr (contained r hr q hq)
      have keep (a : Rectangle) (ha : a ∈ target.erase r) (q : Cell) (hq : q ∈ a.cells) :
          q ∈ rest := by
        have old := contained a (inOriginal a ha) q hq
        have good := (Rectangle.mem_cells a q).mp hq
        obtain ⟨t, _, unique⟩ := cover q old
        have notR : r.fills q = false := by
          by_contra! yes
          have eq : a = r := (unique a ⟨inOriginal a ha, good⟩).trans (unique r ⟨hr, by simpa using yes⟩).symm
          exact (Finset.mem_erase.mp ha).1 eq
        exact List.mem_filter.mpr ⟨old, by simp [notR]⟩
      have coverRest (q : Cell) (hq : q ∈ rest) :
          ∃! a, a ∈ target.erase r ∧ a.fills q = true := by
        obtain ⟨old, qNotR⟩ := List.mem_filter.mp hq
        obtain ⟨a, ha, unique⟩ := cover q old
        have different : a ≠ r := by
          intro eq
          subst a
          simp [ha.2] at qNotR
        exact ⟨a, ⟨Finset.mem_erase.mpr ⟨different, ha.1⟩, ha.2⟩,
          fun b hb => unique b ⟨inOriginal b hb.1, hb.2⟩⟩
      obtain ⟨tail, htail, eqtail⟩ := ih rest (target.erase r) erasedSize
        (fun a ha => available a (inOriginal a ha)) keep coverRest
      refine ⟨r::tail, ?_, ?_⟩
      · simp only [enumerate, List.mem_flatMap]
        exact ⟨r, available r hr, by rw [if_pos pass]; exact List.mem_map.mpr ⟨tail, htail, rfl⟩⟩
      · rw [List.toFinset_cons, eqtail, Finset.insert_erase hr]

def usesEveryEdge (w h : ℕ) (tiles : List Rectangle) : Bool :=
  (List.range w).all (fun x => tiles.any fun r => r.left == x) &&
  (List.range h).all (fun y => tiles.any fun r => r.bottom == y)

def compressedLayouts (w h : ℕ) : List (List Rectangle) :=
  (enumerate (candidates w h) 4 (board w h)).filter (usesEveryEdge w h)

theorem compressedLayouts_complete (w h : ℕ) (target : Finset Rectangle)
    (size : target.card = 4) (fits : ∀ r ∈ target, r ∈ candidates w h)
    (cover : ∀ c ∈ board w h, ∃! r, r ∈ target ∧ r.fills c = true)
    (startsX : ∀ x < w, ∃ r ∈ target, r.left = x)
    (startsY : ∀ y < h, ∃ r ∈ target, r.bottom = y) :
    ∃ layout ∈ compressedLayouts w h, layout.toFinset = target := by
  have contained (r : Rectangle) (hr : r ∈ target) (c : Cell) (hc : c ∈ r.cells) :
      c ∈ board w h := by
    obtain ⟨_, xr, _, yt⟩ := (mem_candidates w h r).mp (fits r hr)
    have bounds := of_decide_eq_true ((Rectangle.mem_cells r c).mp hc)
    exact (mem_board w h c).mpr ⟨bounds.2.1.trans_le xr, bounds.2.2.2.trans_le yt⟩
  obtain ⟨layout, mem, eq⟩ := enumerate_complete _ 4 _ target size
    (candidate_nonempty w h) fits contained cover
  refine ⟨layout, List.mem_filter.mpr ⟨mem, ?_⟩, eq⟩
  unfold usesEveryEdge
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply List.all_eq_true.mpr
  · intro x hx
    obtain ⟨r, hr, same⟩ := startsX x (List.mem_range.mp hx)
    have inLayout : r ∈ layout := by simpa [← eq] using hr
    exact List.any_eq_true.mpr ⟨r, inLayout, by simp [same]⟩
  · intro y hy
    obtain ⟨r, hr, same⟩ := startsY y (List.mem_range.mp hy)
    have inLayout : r ∈ layout := by simpa [← eq] using hr
    exact List.any_eq_true.mpr ⟨r, inLayout, by simp [same]⟩

def layoutTable : ℕ → ℕ → List (List Rectangle)
  | 1, 4 => [[⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 1, 3⟩, ⟨0, 3, 1, 4⟩]]
  | 2, 2 => [[⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 2, 2⟩]]
  | 2, 3 => [[⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 1, 3⟩, ⟨1, 0, 2, 3⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 2, 3⟩, ⟨1, 0, 2, 2⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 3⟩, ⟨1, 0, 2, 2⟩, ⟨1, 2, 2, 3⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 2, 2⟩, ⟨0, 2, 2, 3⟩, ⟨1, 0, 2, 1⟩],
    [⟨0, 0, 1, 2⟩, ⟨0, 2, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 2, 3⟩],
    [⟨0, 0, 1, 2⟩, ⟨0, 2, 2, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 2, 2⟩],
    [⟨0, 0, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨1, 2, 2, 3⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 1, 3⟩, ⟨1, 1, 2, 3⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 2, 3⟩, ⟨1, 1, 2, 2⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 3⟩, ⟨1, 1, 2, 2⟩, ⟨1, 2, 2, 3⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 2, 2⟩, ⟨0, 2, 1, 3⟩, ⟨1, 2, 2, 3⟩]]
  | 3, 2 => [[⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 0, 2, 2⟩, ⟨2, 0, 3, 2⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 2, 1⟩, ⟨2, 0, 3, 2⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 3, 1⟩, ⟨2, 1, 3, 2⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 3, 2⟩, ⟨1, 0, 2, 1⟩, ⟨2, 0, 3, 1⟩],
    [⟨0, 0, 1, 2⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨2, 0, 3, 2⟩],
    [⟨0, 0, 1, 2⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 3, 2⟩, ⟨2, 0, 3, 1⟩],
    [⟨0, 0, 1, 2⟩, ⟨1, 0, 2, 2⟩, ⟨2, 0, 3, 1⟩, ⟨2, 1, 3, 2⟩],
    [⟨0, 0, 1, 2⟩, ⟨1, 0, 3, 1⟩, ⟨1, 1, 2, 2⟩, ⟨2, 1, 3, 2⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 1, 2, 2⟩, ⟨2, 0, 3, 2⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 1, 3, 2⟩, ⟨2, 0, 3, 1⟩],
    [⟨0, 0, 3, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 1, 2, 2⟩, ⟨2, 1, 3, 2⟩]]
  | 4, 1 => [[⟨0, 0, 1, 1⟩, ⟨1, 0, 2, 1⟩, ⟨2, 0, 3, 1⟩, ⟨3, 0, 4, 1⟩]]
  | _, _ => []

set_option maxHeartbeats 0 in
private def table11 : compressedLayouts 1 1 = layoutTable 1 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table12 : compressedLayouts 1 2 = layoutTable 1 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table13 : compressedLayouts 1 3 = layoutTable 1 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table14 : compressedLayouts 1 4 = layoutTable 1 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table21 : compressedLayouts 2 1 = layoutTable 2 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table22 : compressedLayouts 2 2 = layoutTable 2 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table23 : compressedLayouts 2 3 = layoutTable 2 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table24 : compressedLayouts 2 4 = layoutTable 2 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table31 : compressedLayouts 3 1 = layoutTable 3 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table32 : compressedLayouts 3 2 = layoutTable 3 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table33 : compressedLayouts 3 3 = layoutTable 3 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table34 : compressedLayouts 3 4 = layoutTable 3 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table41 : compressedLayouts 4 1 = layoutTable 4 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table42 : compressedLayouts 4 2 = layoutTable 4 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table43 : compressedLayouts 4 3 = layoutTable 4 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table44 : compressedLayouts 4 4 = layoutTable 4 4 := by
  decide +kernel

theorem compressedLayouts_eq_table (w h : ℕ) (wpos : 0 < w) (hpos : 0 < h)
    (wb : w ≤ 4) (hb : h ≤ 4) : compressedLayouts w h = layoutTable w h := by
  interval_cases w <;> interval_cases h
  · exact table11
  · exact table12
  · exact table13
  · exact table14
  · exact table21
  · exact table22
  · exact table23
  · exact table24
  · exact table31
  · exact table32
  · exact table33
  · exact table34
  · exact table41
  · exact table42
  · exact table43
  · exact table44

theorem layout_count :
    ((board 4 4).map fun (w, h) => (compressedLayouts (w+1) (h+1)).length).sum = 25 := by
  simp only [board, show List.range 4 = [0, 1, 2, 3] by decide,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.sum_cons, List.sum_nil, Nat.reduceAdd,
    table11, table12, table13, table14,
    table21, table22, table23, table24,
    table31, table32, table33, table34,
    table41, table42, table43, table44]
  decide +kernel

#print axioms compressedLayouts_complete
#print axioms compressedLayouts_eq_table
#print axioms layout_count

end A387171
