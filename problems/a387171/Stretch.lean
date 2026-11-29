import LayoutSound
import Mathlib.Data.Nat.Find

namespace A387171

open OMA.S_oeis_a387171

structure Axis (n segments : ℕ) where
  cut : ℕ → ℕ
  first : cut 0 = 0
  last : cut segments = n
  increasing : ∀ i j, i < j → j ≤ segments → cut i < cut j

theorem Axis.cut_le {n w : ℕ} (axis : Axis n w) {i j : ℕ} (ordered : i ≤ j)
    (bound : j ≤ w) : axis.cut i ≤ axis.cut j := by
  rcases ordered.lt_or_eq with h | rfl
  · exact (axis.increasing i j h bound).le
  · exact le_rfl

theorem Axis.findInterval {n w : ℕ} (axis : Axis n w) (c : ℕ) (bound : c < n) :
    ∃ i < w, axis.cut i ≤ c ∧ c < axis.cut (i+1) := by
  have found : ∃ j, j ≤ w ∧ c < axis.cut j := ⟨w, le_rfl, by rwa [axis.last]⟩
  let j := Nat.find found
  have hj : j ≤ w ∧ c < axis.cut j := Nat.find_spec found
  have pos : 0 < j := by
    by_contra! zero
    have eq : j = 0 := by omega
    rw [eq, axis.first] at hj
    omega
  have prev : ¬ (j-1 ≤ w ∧ c < axis.cut (j-1)) :=
    Nat.find_min found (show j-1 < j by omega)
  refine ⟨j-1, by omega, ?_, ?_⟩
  · by_contra! h
    exact prev ⟨by omega, h⟩
  · rw [show j-1+1 = j by omega]
    exact hj.2

theorem Axis.interval_iff {n w : ℕ} (axis : Axis n w) (i c l r : ℕ)
    (hi : i < w) (lo : axis.cut i ≤ c) (hi' : c < axis.cut (i+1))
    (hl : l ≤ w) (hr : r ≤ w) :
    (axis.cut l ≤ c ∧ c < axis.cut r) ↔ l ≤ i ∧ i < r := by
  constructor
  · rintro ⟨lc, cr⟩
    constructor
    · by_contra! early
      exact (not_le_of_gt hi') ((axis.cut_le (show i+1 ≤ l by omega) hl).trans lc)
    · by_contra! late
      exact (not_lt_of_ge ((axis.cut_le late hi.le).trans lo)) cr
  · rintro ⟨li, ir⟩
    exact ⟨(axis.cut_le li hi.le).trans lo,
      hi'.trans_le (axis.cut_le (show i+1 ≤ r by omega) hr)⟩

def stretchRectangle {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) : Rectangle :=
  ⟨xs.cut r.left, ys.cut r.bottom, xs.cut r.right, ys.cut r.top⟩

theorem stretchRectangle_fills {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) (allowed : r ∈ candidates w h)
    (x y i j : ℕ) (hi : i < w) (hj : j < h)
    (xl : xs.cut i ≤ x) (xr : x < xs.cut (i+1))
    (yb : ys.cut j ≤ y) (yt : y < ys.cut (j+1)) :
    (stretchRectangle xs ys r).fills (x, y) = r.fills (i, j) := by
  obtain ⟨lr, rw, bt, th⟩ := (mem_candidates w h r).mp allowed
  unfold Rectangle.fills stretchRectangle
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  simpa only [and_assoc] using and_congr
    (xs.interval_iff i x r.left r.right hi xl xr (lr.le.trans rw) rw)
    (ys.interval_iff j y r.bottom r.top hj yb yt (bt.le.trans th) th)

theorem stretch_count {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    {layout : List Rectangle} (layoutMem : layout ∈ compressedLayouts w h)
    (x y : ℕ) (hx : x < n) (hy : y < n) :
    layout.countP (fun r => (stretchRectangle xs ys r).fills (x, y)) = 1 := by
  obtain ⟨_, fits, cover⟩ := compressedLayout_sound w h layoutMem
  obtain ⟨i, hi, xl, xr⟩ := xs.findInterval x hx
  obtain ⟨j, hj, yb, yt⟩ := ys.findInterval y hy
  have eq : layout.countP (fun r => (stretchRectangle xs ys r).fills (x, y)) =
      layout.countP (fun r => r.fills (i, j)) := by
    apply List.countP_congr
    intro r hr
    rw [stretchRectangle_fills xs ys r (fits r hr) x y i j hi hj xl xr yb yt]
  exact eq.trans (cover _ ((mem_board _ _ _).mpr ⟨hi, hj⟩))

theorem stretchRectangle_allowed {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) (allowed : r ∈ candidates w h) :
    stretchRectangle xs ys r ∈ candidates n n := by
  obtain ⟨lr, rw, bt, th⟩ := (mem_candidates w h r).mp allowed
  apply (mem_candidates n n _).mpr
  refine ⟨xs.increasing _ _ lr rw, ?_, ys.increasing _ _ bt th, ?_⟩
  · simpa [stretchRectangle, xs.last] using xs.cut_le rw (le_refl w)
  · simpa [stretchRectangle, ys.last] using ys.cut_le th (le_refl h)

def toPlacement {n : ℕ} (r : Rectangle) (allowed : r ∈ candidates n n) : Placement n :=
  have bounds := (mem_candidates n n r).mp allowed
  ((⟨r.left, bounds.1.trans_le bounds.2.1⟩,
    ⟨r.bottom, bounds.2.2.1.trans_le bounds.2.2.2⟩),
    (⟨r.right-r.left-1, by omega⟩, ⟨r.top-r.bottom-1, by omega⟩))

def Rectangle.dimensions (r : Rectangle) : ℕ × ℕ :=
  (min (r.right-r.left) (r.top-r.bottom), max (r.right-r.left) (r.top-r.bottom))

theorem toPlacement_specs {n : ℕ} (r : Rectangle) (valid : r ∈ candidates n n) :
    fits (toPlacement r valid) ∧ shape (toPlacement r valid) = r.dimensions ∧
      ∀ c : Fin n × Fin n, covers (toPlacement r valid) c ↔ r.fills (c.1.val, c.2.val) = true := by
  obtain ⟨lr, rn, bt, tn⟩ := (mem_candidates n n r).mp valid
  have dx : r.right-r.left-1+1 = r.right-r.left := by omega
  have dy : r.top-r.bottom-1+1 = r.top-r.bottom := by omega
  have xr : r.left+(r.right-r.left) = r.right := by omega
  have yt : r.bottom+(r.top-r.bottom) = r.top := by omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [fits, toPlacement, dx, dy, xr, yt] using And.intro rn tn
  · simp [shape, Rectangle.dimensions, toPlacement, dx, dy]
  · intro c
    simp [covers, Rectangle.fills, toPlacement, dx, dy, xr, yt, Fin.le_def]

theorem card_filter_list_indices {α : Type*} (items : List α) (test : α → Bool) :
    ((Finset.univ : Finset (Fin items.length)).filter
      (fun i => test items[i] = true)).card = items.countP test := by
  conv_rhs => rw [← List.map_getElem_finRange items, List.countP_map]
  have indices : (List.finRange items.length).toFinset =
      (Finset.univ : Finset (Fin items.length)) := by
    ext i
    simp
  rw [← indices, ← List.toFinset_filter, List.toFinset_card_of_nodup
    ((List.nodup_finRange _).filter _), List.countP_eq_length_filter]
  rfl

theorem card_filter_cast {a b : ℕ} (eq : a = b) (pred : Fin b → Prop)
    [DecidablePred pred] :
    ((Finset.univ : Finset (Fin a)).filter (fun i => pred (Fin.cast eq i))).card =
      ((Finset.univ : Finset (Fin b)).filter pred).card := by
  subst b
  rfl

theorem stretch_placements {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    {layout : List Rectangle} (member : layout ∈ compressedLayouts w h) :
    ∃ p : Fin 4 → Placement n, (∀ i, fits (p i)) ∧ ExactCover p ∧
      shapeSet p = (layout.map fun r => (stretchRectangle xs ys r).dimensions).toFinset := by
  obtain ⟨size, allowed, _⟩ := compressedLayout_sound w h member
  let rect (i : Fin layout.length) := stretchRectangle xs ys layout[i]
  have valid (i : Fin layout.length) : rect i ∈ candidates n n :=
    stretchRectangle_allowed xs ys _ (allowed _ (List.getElem_mem i.isLt))
  let place (i : Fin layout.length) := toPlacement (rect i) (valid i)
  let p (i : Fin 4) := place (Fin.cast size.symm i)
  have spec (i : Fin layout.length) := toPlacement_specs (rect i) (valid i)
  refine ⟨p, fun i => (spec (Fin.cast size.symm i)).1, ?_, ?_⟩
  · apply (exactCover_iff_card p).mpr
    intro c
    classical
    have pred (i : Fin 4) : covers (p i) c ↔
        (rect (Fin.cast size.symm i)).fills (c.1.val, c.2.val) = true :=
      (spec (Fin.cast size.symm i)).2.2 c
    calc
      _ = (Finset.univ.filter fun i : Fin 4 =>
          (rect (Fin.cast size.symm i)).fills (c.1.val, c.2.val) = true).card := by
            congr 1
            ext i
            simp [pred]
      _ = (Finset.univ.filter fun i : Fin layout.length =>
          (rect i).fills (c.1.val, c.2.val) = true).card := card_filter_cast size.symm (fun i => (rect i).fills (c.1.val, c.2.val) = true)
      _ = layout.countP (fun r => (stretchRectangle xs ys r).fills (c.1.val, c.2.val)) :=
        card_filter_list_indices layout (fun r => (stretchRectangle xs ys r).fills (c.1.val, c.2.val))
      _ = 1 := stretch_count xs ys member c.1.val c.2.val c.1.isLt c.2.isLt
  · ext pair
    simp only [shapeSet, Finset.mem_image, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, hi⟩
      let j := Fin.cast size.symm i
      exact ⟨layout[j], List.getElem_mem j.isLt, (spec j).2.1.symm.trans hi⟩
    · rintro ⟨r, mem, eq⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
      let idx : Fin layout.length := ⟨j, hj⟩
      refine ⟨Fin.cast size idx, ?_⟩
      have h := (spec idx).2.1
      simpa [p, idx] using h.trans eq

#print axioms stretch_placements

end A387171
