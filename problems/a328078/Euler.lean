import OMAReductions.R_oeis_a328078_R1_H3_R1

namespace A328078Euler

open OMA.S_oeis_a328078

/-- A fresh prefix crossing cannot change the pen state if there is no wall. -/
theorem penDown_eq_of_gap (wall : ℕ → Bool) {a b : ℕ} (hab : a ≤ b)
    (gap : ∀ i, a < i → i ≤ b → wall i = false) :
    penDown wall a = penDown wall b := by
  have eq :
      ((Finset.Icc 1 a).filter (fun i => wall i = true)) =
      ((Finset.Icc 1 b).filter (fun i => wall i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨low, high⟩, on⟩
      exact ⟨⟨low, high.trans hab⟩, on⟩
    · rintro ⟨⟨low, high⟩, on⟩
      refine ⟨⟨low, ?_⟩, on⟩
      by_contra h
      rw [gap i (Nat.lt_of_not_ge h) high] at on
      cases on
  unfold penDown
  rw [eq]

/-- Every pen-down segment is joined by pen-down edges to the last crossed wall
or to the starting boundary if no wall has been crossed. -/
theorem penDown_run (wall : ℕ → Bool) {b : ℕ} (down : penDown wall b = true) :
    ∃ a ≤ b, (a = 0 ∨ wall a = true) ∧
      ∀ i, a ≤ i → i ≤ b → penDown wall i = true := by
  let crossed := insert 0 ((Finset.Icc 1 b).filter (fun i => wall i = true))
  have ne : crossed.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let a := crossed.max' ne
  have a_mem : a ∈ crossed := Finset.max'_mem _ _
  have bound : a ≤ b := by
    rcases Finset.mem_insert.mp a_mem with h | h
    · simp [h]
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
  have start : a = 0 ∨ wall a = true := by
    rcases Finset.mem_insert.mp a_mem with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mp h).2
  refine ⟨a, bound, start, fun i hia hib => ?_⟩
  rw [penDown_eq_of_gap wall hib ?_, down]
  intro j hij hjb
  cases h : wall j with
  | false => rfl
  | true =>
    have j_mem : j ∈ crossed := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjb⟩, h⟩)
    have hja : j ≤ a := Finset.le_max' _ _ j_mem
    omega

/-- Every new vertical segment lies in an uninterrupted run starting on an
older horizontal wall, with the bottom boundary as the default. -/
theorem vertical_weave_run {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d true g).vertical x y = true)
    (new : g.vertical x y = false) :
    x < s ∧ ∃ a ≤ y, (a = 0 ∨ g.horizontal x a = true) ∧
      ∀ i, a ≤ i → i ≤ y → (weave s d true g).vertical x i = true := by
  simp only [weave, if_true, new, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at drawn
  obtain ⟨⟨interior, below⟩, down⟩ := drawn
  obtain ⟨a, ha, start, run⟩ := penDown_run (g.horizontal x) down
  refine ⟨interior.2.1, a, ha, start, fun i hia hiy => ?_⟩
  simp only [weave, if_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨⟨interior, hiy.trans_lt below⟩, run i hia hiy⟩

/-- Every new horizontal segment lies in an uninterrupted run starting on an
older vertical wall, with the left boundary as the default. -/
theorem horizontal_weave_run {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d false g).horizontal x y = true)
    (new : g.horizontal x y = false) :
    y < s ∧ ∃ a ≤ x, (a = 0 ∨ g.vertical a y = true) ∧
      ∀ i, a ≤ i → i ≤ x → (weave s d false g).horizontal i y = true := by
  simp only [weave, Bool.false_eq_true, if_false, new, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at drawn
  obtain ⟨⟨interior, below⟩, down⟩ := drawn
  obtain ⟨a, ha, start, run⟩ := penDown_run (fun i => g.vertical i y) down
  refine ⟨interior.2.1, a, ha, start, fun i hia hix => ?_⟩
  simp only [weave, Bool.false_eq_true, if_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact Or.inr ⟨⟨interior, hix.trans_lt below⟩, run i hia hix⟩

/-- Two lattice vertices are joined exactly along drawn unit segments. -/
def wallGraph (g : Grid) : SimpleGraph (ℕ × ℕ) :=
  SimpleGraph.fromRel fun u v =>
    (v = (u.1, u.2 + 1) ∧ g.vertical u.1 u.2 = true) ∨
    (v = (u.1 + 1, u.2) ∧ g.horizontal u.1 u.2 = true)

theorem vertical_adj (g : Grid) {x y : ℕ} (h : g.vertical x y = true) :
    (wallGraph g).Adj (x, y) (x, y + 1) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  exact ⟨by simp, Or.inl (Or.inl ⟨rfl, h⟩)⟩

theorem horizontal_adj (g : Grid) {x y : ℕ} (h : g.horizontal x y = true) :
    (wallGraph g).Adj (x, y) (x + 1, y) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  exact ⟨by simp, Or.inl (Or.inr ⟨rfl, h⟩)⟩

/-- A consecutive chain of adjacent vertices gives a graph walk. -/
private theorem reachable_of_run {V : Type} (G : SimpleGraph V)
    (point : ℕ → V) {a b : ℕ} (hab : a ≤ b)
    (run : ∀ i, a ≤ i → i < b → G.Adj (point i) (point (i+1))) :
    G.Reachable (point a) (point b) := by
  induction b, hab using Nat.le_induction with
  | base => exact SimpleGraph.Reachable.rfl
  | succ b hab ih =>
    exact (ih (fun i hai hib => run i hai (by omega))).trans
      (run b hab (by omega)).reachable

/-- Every new vertical edge is joined in the augmented graph to its start. -/
theorem vertical_weave_reachable {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d true g).vertical x y = true)
    (new : g.vertical x y = false) :
    x < s ∧ ∃ a ≤ y, (a = 0 ∨ g.horizontal x a = true) ∧
      (wallGraph (weave s d true g)).Reachable (x, a) (x, y + 1) := by
  obtain ⟨bound, a, ha, start, run⟩ := vertical_weave_run g drawn new
  exact ⟨bound, a, ha, start, reachable_of_run _ (fun i => (x,i)) (by omega)
    (fun i hai hiy => vertical_adj _ (run i hai (by omega)))⟩

/-- Every new horizontal edge is joined in the augmented graph to its start. -/
theorem horizontal_weave_reachable {s d x y : ℕ} (g : Grid)
    (drawn : (weave s d false g).horizontal x y = true)
    (new : g.horizontal x y = false) :
    y < s ∧ ∃ a ≤ x, (a = 0 ∨ g.vertical a y = true) ∧
      (wallGraph (weave s d false g)).Reachable (a, y) (x + 1, y) := by
  obtain ⟨bound, a, ha, start, run⟩ := horizontal_weave_run g drawn new
  exact ⟨bound, a, ha, start, reachable_of_run _ (fun i => (i,y)) (by omega)
    (fun i hai hix => horizontal_adj _ (run i hai (by omega)))⟩

theorem weave_keeps_vertical (g : Grid) {s d x y : ℕ} (upright : Bool)
    (h : g.vertical x y = true) : (weave s d upright g).vertical x y = true := by
  cases upright <;> simp [weave, h]

theorem weave_keeps_horizontal (g : Grid) {s d x y : ℕ} (upright : Bool)
    (h : g.horizontal x y = true) : (weave s d upright g).horizontal x y = true := by
  cases upright <;> simp [weave, h]

theorem wallGraph_le_weave (g : Grid) (s d : ℕ) (upright : Bool) :
    wallGraph g ≤ wallGraph (weave s d upright g) := by
  intro u v h
  have preserve (a b : ℕ × ℕ) :
      ((b = (a.1, a.2 + 1) ∧ g.vertical a.1 a.2 = true) ∨
       (b = (a.1 + 1, a.2) ∧ g.horizontal a.1 a.2 = true)) →
       (wallGraph (weave s d upright g)).Adj a b := by
    rintro (⟨rfl, wall⟩ | ⟨rfl, wall⟩)
    · exact vertical_adj _ (weave_keeps_vertical g upright wall)
    · exact horizontal_adj _ (weave_keeps_horizontal g upright wall)
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, forward | reverse⟩
  · exact preserve u v forward
  · exact (preserve v u reverse).symm

/-- All four boundary sides are reachable from the bottom-left corner. -/
theorem boundary_vertical_start {s x y : ℕ} (h : (boundary s).vertical x y = true) :
    (wallGraph (boundary s)).Reachable (0,0) (x,y) := by
  have hx : x = 0 ∨ x = s := (by simpa [boundary] using h : (x = 0 ∨ x = s) ∧ y < s).1
  have hy : y < s := (by simpa [boundary] using h : (x = 0 ∨ x = s) ∧ y < s).2
  have bottom : (wallGraph (boundary s)).Reachable (0,0) (x,0) :=
    reachable_of_run _ (fun i => (i,0)) (Nat.zero_le x)
      (fun i _ hi => horizontal_adj _ (by simp [boundary]; omega))
  exact bottom.trans (reachable_of_run _ (fun i => (x,i)) (Nat.zero_le y)
    (fun i _ hi => vertical_adj _ (by simp [boundary, hx]; omega)))

theorem boundary_horizontal_start {s x y : ℕ} (h : (boundary s).horizontal x y = true) :
    (wallGraph (boundary s)).Reachable (0,0) (x,y) := by
  have hy : y = 0 ∨ y = s := (by simpa [boundary] using h : (y = 0 ∨ y = s) ∧ x < s).1
  have hx : x < s := (by simpa [boundary] using h : (y = 0 ∨ y = s) ∧ x < s).2
  have left : (wallGraph (boundary s)).Reachable (0,0) (0,y) :=
    reachable_of_run _ (fun i => (0,i)) (Nat.zero_le y)
      (fun i _ hi => vertical_adj _ (by simp [boundary]; omega))
  exact left.trans (reachable_of_run _ (fun i => (i,y)) (Nat.zero_le x)
    (fun i _ hi => horizontal_adj _ (by simp [boundary, hy]; omega)))

/-- Every drawn segment starts at a vertex reachable from the bottom-left corner. -/
def Rooted (g : Grid) : Prop :=
  (∀ x y, g.vertical x y = true → (wallGraph g).Reachable (0,0) (x,y)) ∧
  (∀ x y, g.horizontal x y = true → (wallGraph g).Reachable (0,0) (x,y))

theorem weave_rooted (g : Grid) (s d : ℕ) (upright : Bool)
    (bottom : ∀ x < s, g.horizontal x 0 = true)
    (left : ∀ y < s, g.vertical 0 y = true) (rooted : Rooted g) :
    Rooted (weave s d upright g) := by
  have preserve := wallGraph_le_weave g s d upright
  cases upright with
  | false =>
    refine ⟨fun x y h => (rooted.1 x y h).mono preserve, fun x y h => ?_⟩
    cases old : g.horizontal x y with
    | true => exact (rooted.2 x y old).mono preserve
    | false =>
      obtain ⟨bound, a, _, start, reaches⟩ := horizontal_weave_reachable g h old
      have atStart : (wallGraph g).Reachable (0,0) (a,y) := by
        rcases start with rfl | wall
        · exact rooted.1 0 y (left y bound)
        · exact rooted.1 a y wall
      exact ((atStart.mono preserve).trans reaches).trans (horizontal_adj _ h).reachable.symm
  | true =>
    refine ⟨fun x y h => ?_, fun x y h => (rooted.2 x y h).mono preserve⟩
    cases old : g.vertical x y with
    | true => exact (rooted.1 x y old).mono preserve
    | false =>
      obtain ⟨bound, a, _, start, reaches⟩ := vertical_weave_reachable g h old
      have atStart : (wallGraph g).Reachable (0,0) (x,a) := by
        rcases start with rfl | wall
        · exact rooted.2 x 0 (bottom x bound)
        · exact rooted.2 x a wall
      exact ((atStart.mono preserve).trans reaches).trans (vertical_adj _ h).reachable.symm

/-- Keeping the final lattice fixed, every pass preserves the boundary and
joins every drawn segment to its bottom-left corner. -/
theorem passes_rooted (s k : ℕ) :
    (∀ x < s, (passes s k).horizontal x 0 = true) ∧
    (∀ y < s, (passes s k).vertical 0 y = true) ∧ Rooted (passes s k) := by
  induction k with
  | zero =>
    exact ⟨fun x hx => by simp [passes, boundary, hx],
      fun y hy => by simp [passes, boundary, hy],
      fun _ _ h => boundary_vertical_start h,
      fun _ _ h => boundary_horizontal_start h⟩
  | succ k ih =>
    rw [passes]
    exact ⟨fun x hx => weave_keeps_horizontal _ _ (ih.1 x hx),
      fun y hy => weave_keeps_vertical _ _ (ih.2.1 y hy),
      weave_rooted _ _ _ _ ih.1 ih.2.1 ih.2.2⟩

theorem grid_rooted (n : ℕ) : Rooted (grid n) :=
  (passes_rooted (side n) n).2.2

#print axioms grid_rooted

end A328078Euler
