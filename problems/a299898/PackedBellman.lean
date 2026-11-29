import FiniteBellman

namespace A299898

open OMA.S_oeis_a299898

structure Arc where
  source : ℕ
  destination : ℕ
  shift : Vec
  deriving DecidableEq

def directedArcs : List Arc :=
  edges.flatMap fun (u, v, x, y, z) =>
    [⟨u, v, ⟨x, y, z⟩⟩, ⟨v, u, ⟨-x, -y, -z⟩⟩]

theorem neighbor_iff_arc (u : ℕ) (z : Vec) (v : Vertex) :
    v ∈ neighbors (atCell u z) ↔
      ∃ e ∈ directedArcs, e.source = u ∧ v = atCell e.destination (z.add e.shift) := by
  constructor
  · intro h
    simp only [neighbors, List.mem_toFinset, List.mem_flatMap] at h
    obtain ⟨⟨a, b, x, y, w⟩, member, h⟩ := h
    simp only [List.mem_append] at h
    rcases h with h | h
    · by_cases eq : u = a
      · simp [atCell, eq] at h
        refine ⟨⟨a, b, ⟨x, y, w⟩⟩, ?_, eq.symm, ?_⟩
        · exact List.mem_flatMap.mpr ⟨(a, b, x, y, w), member, by simp⟩
        · simpa [Vec.add, atCell] using h
      · simp [atCell, eq] at h
    · by_cases eq : u = b
      · simp [atCell, eq] at h
        refine ⟨⟨b, a, ⟨-x, -y, -w⟩⟩, ?_, eq.symm, ?_⟩
        · exact List.mem_flatMap.mpr ⟨(a, b, x, y, w), member, by simp⟩
        · simpa [Vec.add, atCell, sub_eq_add_neg] using h
      · simp [atCell, eq] at h
  · rintro ⟨e, he, source, rfl⟩
    simp only [directedArcs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨⟨a, b, x, y, w⟩, member, first | second⟩ := he
    · subst e
      simp only [neighbors, List.mem_toFinset, List.mem_flatMap]
      refine ⟨(a, b, x, y, w), member, List.mem_append.mpr (Or.inl ?_)⟩
      simp [atCell, Vec.add, ← source]
    · subst e
      simp only [neighbors, List.mem_toFinset, List.mem_flatMap]
      refine ⟨(a, b, x, y, w), member, List.mem_append.mpr (Or.inr ?_)⟩
      simp [atCell, Vec.add, ← source, sub_eq_add_neg]

theorem directed_shifts_checked :
    directedArcs.all (fun e => decide (e.shift ∈ shifts)) = true := by
  decide +kernel

def arcsAt (s : Vec) : List Arc := directedArcs.filter fun e => decide (e.shift = s)

def endpointsAt : ℤ → ℤ → ℤ → List (ℕ × ℕ)
  | -1, 0, 0 => [(62, 33), (63, 33), (63, 34), (62, 35), (64, 35), (63, 36), (64, 36)]
  | -1, 1, -1 => [(52, 66), (60, 68), (69, 71), (70, 72)]
  | -1, 1, 0 => [(54, 41), (55, 41), (55, 42), (54, 43), (56, 43), (55, 44), (56, 44)]
  | 0, -1, 0 => [(42, 34), (45, 37), (60, 52), (61, 53), (67, 65), (68, 66), (70, 69), (72, 71)]
  | 0, -1, 1 => [(46, 49), (46, 50), (47, 49), (47, 51), (48, 50), (48, 51), (48, 53)]
  | 0, 0, -1 => [(57, 38), (58, 38), (57, 39), (59, 39), (58, 40), (59, 40), (61, 40)]
  | 0, 0, 0 => [(1, 2), (2, 1), (1, 3), (3, 1), (1, 4), (4, 1), (1, 5), (5, 1),
      (2, 6), (6, 2), (2, 7), (7, 2), (2, 8), (8, 2), (3, 6), (6, 3),
      (3, 9), (9, 3), (3, 10), (10, 3), (4, 7), (7, 4), (4, 11), (11, 4),
      (4, 12), (12, 4), (5, 8), (8, 5), (5, 10), (10, 5), (5, 12), (12, 5),
      (6, 13), (13, 6), (6, 14), (14, 6), (7, 15), (15, 7), (7, 16), (16, 7),
      (8, 14), (14, 8), (8, 16), (16, 8), (9, 17), (17, 9), (9, 18), (18, 9),
      (9, 19), (19, 9), (10, 14), (14, 10), (10, 20), (20, 10), (11, 21), (21, 11),
      (11, 22), (22, 11), (11, 23), (23, 11), (12, 16), (16, 12), (12, 24), (24, 12),
      (13, 25), (25, 13), (13, 26), (26, 13), (13, 27), (27, 13), (14, 28), (28, 14),
      (15, 29), (29, 15), (15, 30), (30, 15), (15, 31), (31, 15), (16, 32), (32, 16),
      (17, 27), (27, 17), (17, 33), (33, 17), (17, 34), (34, 17), (18, 33), (33, 18),
      (18, 35), (35, 18), (18, 36), (36, 18), (19, 34), (34, 19), (19, 36), (36, 19),
      (19, 37), (37, 19), (20, 38), (38, 20), (20, 39), (39, 20), (20, 40), (40, 20),
      (21, 31), (31, 21), (21, 41), (41, 21), (21, 42), (42, 21), (22, 41), (41, 22),
      (22, 43), (43, 22), (22, 44), (44, 22), (23, 42), (42, 23), (23, 44), (44, 23),
      (23, 45), (45, 23), (24, 46), (46, 24), (24, 47), (47, 24), (24, 48), (48, 24),
      (25, 49), (49, 25), (25, 50), (50, 25), (25, 51), (51, 25), (26, 50), (50, 26),
      (26, 52), (52, 26), (26, 53), (53, 26), (27, 51), (51, 27), (27, 53), (53, 27),
      (28, 54), (54, 28), (28, 55), (55, 28), (28, 56), (56, 28), (29, 57), (57, 29),
      (29, 58), (58, 29), (29, 59), (59, 29), (30, 58), (58, 30), (30, 60), (60, 30),
      (30, 61), (61, 30), (31, 59), (59, 31), (31, 61), (61, 31), (32, 62), (62, 32),
      (32, 63), (63, 32), (32, 64), (64, 32), (35, 43), (43, 35), (37, 65), (65, 37),
      (37, 66), (66, 37), (38, 56), (56, 38), (39, 65), (65, 39), (45, 67), (67, 45),
      (45, 68), (68, 45), (46, 64), (64, 46), (47, 67), (67, 47), (49, 57), (57, 49),
      (52, 69), (69, 52), (54, 69), (69, 54), (60, 70), (70, 60), (62, 70), (70, 62),
      (65, 71), (71, 65), (66, 71), (71, 66), (67, 72), (72, 67), (68, 72), (72, 68)]
  | 0, 0, 1 => [(38, 57), (38, 58), (39, 57), (39, 59), (40, 58), (40, 59), (40, 61)]
  | 0, 1, -1 => [(49, 46), (50, 46), (49, 47), (51, 47), (50, 48), (51, 48), (53, 48)]
  | 0, 1, 0 => [(34, 42), (37, 45), (52, 60), (53, 61), (65, 67), (66, 68), (69, 70), (71, 72)]
  | 1, -1, 0 => [(41, 54), (41, 55), (42, 55), (43, 54), (43, 56), (44, 55), (44, 56)]
  | 1, -1, 1 => [(66, 52), (68, 60), (71, 69), (72, 70)]
  | 1, 0, 0 => [(33, 62), (33, 63), (34, 63), (35, 62), (35, 64), (36, 63), (36, 64)]
  | _, _, _ => []

def tableMatches (s : Vec) : Bool :=
  decide (endpointsAt s.x s.y s.z = (arcsAt s).map fun e => (e.source, e.destination))

theorem edge_groups_checked : shifts.all tableMatches = true := by
  decide +kernel

theorem endpointsAt_eq (s : Vec) (hs : s ∈ shifts) :
    endpointsAt s.x s.y s.z = (arcsAt s).map fun e => (e.source, e.destination) :=
  of_decide_eq_true (List.all_eq_true.mp edge_groups_checked s hs)

abbrev DistanceRows := Vec → ℕ × ℕ

abbrev RowsRead (rows : DistanceRows) (distance : Vertex → ℕ) :=
  ∀ u z, readDistanceRow u (rows z) = distance (atCell u z)

def evaluatedArcs (rows : DistanceRows) (z : Vec) : List (ℕ × ℕ × ℕ) :=
  let home := rows z
  shifts.flatMap fun s =>
    let away := rows (z.add s)
    (endpointsAt s.x s.y s.z).map fun (u, v) =>
      (u, readDistanceRow u home, readDistanceRow v away)

theorem evaluatedArcs_spec (rows : DistanceRows) (distance : Vertex → ℕ)
    (reads : RowsRead rows distance) (z : Vec) (u d e : ℕ) :
    (u, d, e) ∈ evaluatedArcs rows z ↔
      d = distance (atCell u z) ∧
        ∃ v ∈ neighbors (atCell u z), e = distance v := by
  change (_ ∈ shifts.flatMap _) ↔ _
  rw [List.mem_flatMap]
  have reduce (s : Vec) (hs : s ∈ shifts) :
      (u, d, e) ∈ (endpointsAt s.x s.y s.z).map
        (fun (q, w) => (q, readDistanceRow q (rows z),
          readDistanceRow w (rows (z.add s)))) ↔
      ∃ arc ∈ directedArcs, arc.shift = s ∧ arc.source = u ∧
        readDistanceRow arc.source (rows z) = d ∧
        readDistanceRow arc.destination (rows (z.add s)) = e := by
    rw [endpointsAt_eq s hs, List.map_map]
    simp [arcsAt, List.mem_map, List.mem_filter, Function.comp_def, and_assoc]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨arc, member, rfl, source, value, next⟩ := (reduce s hs).mp h
    subst u
    refine ⟨?_, atCell arc.destination (z.add arc.shift), ?_, ?_⟩
    · simpa [atCell, cell] using value.symm.trans
        (reads arc.source z)
    · exact (neighbor_iff_arc _ _ _).mpr ⟨arc, member, rfl, rfl⟩
    · simpa [atCell, cell] using next.symm.trans
        (reads arc.destination (z.add arc.shift))
  · rintro ⟨rfl, v, edge, rfl⟩
    obtain ⟨arc, member, source, rfl⟩ := (neighbor_iff_arc _ _ _).mp edge
    have memShift : arc.shift ∈ shifts :=
      of_decide_eq_true (List.all_eq_true.mp directed_shifts_checked arc member)
    refine ⟨arc.shift, memShift, (reduce arc.shift memShift).mpr ?_⟩
    refine ⟨arc, member, rfl, source, ?_, ?_⟩
    · simpa [atCell, cell, source] using reads arc.source z
    · simpa [atCell, cell] using reads arc.destination (z.add arc.shift)

def descendingSources (evaluations : List (ℕ × ℕ × ℕ)) : List ℕ :=
  evaluations.filterMap fun (u, d, e) => if d = e+1 then some u else none

def descendingMask (evaluations : List (ℕ × ℕ × ℕ)) : ℕ :=
  evaluations.foldl (fun mask (u, d, e) => if d = e+1 then mask ||| (1 <<< u) else mask) 0

theorem descendingMask_testBit (evaluations : List (ℕ × ℕ × ℕ)) (k : ℕ) :
    (descendingMask evaluations).testBit k = (descendingSources evaluations).contains k := by
  have fold (initial : ℕ) : ((evaluations.foldl
      (fun mask (u, d, e) => if d = e+1 then mask ||| (1 <<< u) else mask) initial).testBit k) =
      (initial.testBit k || (descendingSources evaluations).contains k) := by
    induction evaluations generalizing initial with
    | nil => simp [descendingSources]
    | cons arc arcs ih =>
      obtain ⟨u, d, e⟩ := arc
      by_cases h : d = e+1
      · simp only [List.foldl_cons, if_pos h]
        rw [ih]
        simp [descendingSources, h, Nat.shiftLeft_eq, Nat.testBit_two_pow, Bool.or_assoc,
          eq_comm, Bool.beq_eq_decide_eq]
      · simp [List.foldl_cons, ih, descendingSources, h]
  simpa [descendingMask] using fold 0

def checkPackedCell (rows : DistanceRows) (z : Vec) : Bool :=
  let evaluations := evaluatedArcs rows z
  let descending := descendingMask evaluations
  let home := rows z
  evaluations.all (fun (_, d, e) => decide (d ≤ e+1)) &&
    (List.range 72).all fun k =>
      let v := atCell (k+1) z
      decide (readDistanceRow (k+1) home = 0 ↔ v = seed) &&
        (decide (v = seed) || descending.testBit (k+1))

theorem checkPackedCell_sound (rows : DistanceRows) (distance : Vertex → ℕ)
    (reads : RowsRead rows distance) (z : Vec) (checked : checkPackedCell rows z = true)
    (u : ℕ) (valid : 1 ≤ u ∧ u ≤ 72) :
    BellmanAt distance (atCell u z) := by
  have both := Bool.and_eq_true_iff.mp checked
  have idx : u-1 ∈ List.range 72 := by simp only [List.mem_range]; omega
  have localCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp both.2 (u-1) idx)
  have index : u-1+1 = u := by omega
  simp only [index, decide_eq_true_eq] at localCheck
  have zero := localCheck.1
  set v := atCell u z with hv
  refine ⟨?_, ?_, ?_⟩
  · have e : readDistanceRow u (rows z) = distance v := by
      exact reads u z
    change distance v = 0 ↔ v = seed
    rw [← e]
    exact zero
  · intro w incoming
    have edge := neighbor_symm incoming
    have mem := (evaluatedArcs_spec rows distance reads z u (distance v) (distance w)).2 ⟨rfl, w, edge, rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp both.1 _ mem)
  · intro nonseed
    have descend := (Bool.or_eq_true_iff.mp localCheck.2).resolve_left (by simpa using nonseed)
    rw [descendingMask_testBit] at descend
    have m := List.contains_iff_mem.mp descend
    obtain ⟨⟨source, d, e⟩, member, eq⟩ := List.mem_filterMap.mp m
    change (if d = e+1 then some source else none) = some u at eq
    by_cases hd : d = e+1
    · have eqSource : source = u := Option.some.inj (by simpa only [if_pos hd] using eq)
      subst source
      obtain ⟨same, w, edge, next⟩ := (evaluatedArcs_spec rows distance reads z u d e).mp member
      exact ⟨w, neighbor_symm edge, same.symm.trans (hd.trans (congrArg (·+1) next))⟩
    · simp [hd] at eq

def smallCells : List Vec :=
  cones.flatMap fun c => smallCoordinates.map c.point

theorem finite_bellman_of_packed (rows : DistanceRows)
    (reads : RowsRead rows (candidateDistance baseDistance))
    (checked : ∀ z ∈ smallCells, checkPackedCell rows z = true) :
    ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance baseDistance) v := by
  intro v valid small
  obtain ⟨c, member, coords, point, bounds⟩ := small
  have seen : cell v ∈ smallCells := List.mem_flatMap.mpr
    ⟨c, member, List.mem_map.mpr ⟨coords, smallCoordinates_complete coords bounds, point⟩⟩
  have localPass := checkPackedCell_sound rows _ reads (cell v) (checked _ seen) v.1 valid
  rw [atCell_cell] at localPass
  exact localPass

set_option maxHeartbeats 0 in
theorem packed_origin_checked : checkPackedCell distanceRow ⟨0, 0, 0⟩ = true := by
  decide +kernel

#print axioms finite_bellman_of_packed
#print axioms checkPackedCell_sound
#print axioms packed_origin_checked

end A299898
