import OMAStatements.S_oeis_a069198

namespace A069198

open OMA.S_oeis_a069198

def advance (p : ℕ × ℕ) : ℕ × ℕ := (p.2, step (p.1 + p.2))

def predecessors (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  ([1, 2, 3].map fun d => (d * p.2 - p.1, p.1)).filter
    (fun q => decide (0 < q.1 ∧ advance q = p))

private theorem predecessor_complete (q : ℕ × ℕ) (hq : 0 < q.1) :
    q ∈ predecessors (advance q) := by
  obtain ⟨x, y⟩ := q
  have he : x + y = step (x + y) ∨ x + y = 2 * step (x + y) ∨
      x + y = 3 * step (x + y) := by
    unfold step
    split
    · omega
    · split <;> omega
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ?_, by simpa using hq⟩
  rcases he with he | he | he
  · exact ⟨1, by decide, Prod.ext (by simp [advance]; omega) rfl⟩
  · exact ⟨2, by decide, Prod.ext (by change 2 * step (x + y) - y = x; omega) rfl⟩
  · exact ⟨3, by decide, Prod.ext (by change 3 * step (x + y) - y = x; omega) rfl⟩

/-- Two nontrivial cycles of the positive-pair recurrence. -/
def smallCycles : List (ℕ × ℕ) :=
  [(5, 4), (4, 3), (3, 7), (7, 5), (33, 65), (65, 49), (49, 38), (38, 29), (29, 67), (67, 32),
   (32, 33)]

/-- The union of their positive predecessor sets, computed by reverse search
and certified closed under all positive predecessors below. -/
private def smallCycleBasins : List (ℕ × ℕ) :=
  [(1, 5), (2, 3), (2, 7), (2, 11), (2, 22), (2, 97), (3, 5), (3, 7), (3, 13), (3, 66), (4,
   1), (4, 3), (4, 12), (4, 56), (5, 2), (5, 4), (5, 28), (6, 8), (7, 2), (7, 3), (7, 5), (7,
   15), (7, 59), (7, 75), (8, 7), (8, 10), (8, 87), (8, 126), (8, 189), (9, 1), (9, 2), (10,
   3), (10, 6), (10, 71), (10, 79), (11, 3), (11, 13), (11, 490), (12, 2), (12, 3), (12, 8),
   (12, 12), (12, 24), (12, 178), (12, 382), (13, 8), (14, 1), (15, 11), (18, 3), (18, 6),
   (18, 15), (19, 2), (20, 2), (20, 38), (22, 8), (22, 27), (23, 3), (23, 89), (24, 12), (27,
   18), (27, 27), (27, 49), (27, 54), (28, 11), (28, 116), (29, 67), (31, 2), (31, 351), (32,
   4), (32, 33), (33, 65), (33, 91), (35, 471), (36, 3), (37, 271), (38, 7), (38, 29), (40,
   93), (41, 58), (42, 2), (48, 75), (48, 82), (48, 158), (48, 362), (49, 38), (49, 111), (49,
   188), (51, 5), (51, 113), (52, 7), (53, 358), (54, 27), (56, 20), (56, 145), (58, 33), (59,
   22), (59, 99), (60, 12), (60, 206), (61, 10), (62, 51), (63, 198), (64, 2), (65, 49), (66,
   23), (67, 32), (67, 106), (67, 193), (69, 10), (71, 27), (72, 249), (72, 555), (75, 41),
   (75, 126), (78, 240), (79, 5), (79, 89), (80, 191), (82, 65), (87, 95), (89, 56), (91, 62),
   (93, 133), (94, 20), (95, 2), (95, 91), (97, 33), (99, 79), (103, 87), (105, 29), (106,
   173), (107, 178), (108, 4), (108, 783), (111, 7), (111, 80), (113, 82), (116, 48), (120,
   27), (120, 429), (123, 543), (126, 67), (129, 111), (130, 323), (132, 10), (133, 41), (133,
   113), (135, 27), (137, 165), (138, 99), (145, 67), (148, 10), (149, 33), (151, 158), (154,
   425), (155, 23), (158, 103), (159, 138), (162, 33), (164, 4), (165, 151), (165, 402), (167,
   219), (170, 7), (172, 29), (173, 93), (175, 51), (177, 48), (178, 95), (183, 204), (188,
   79), (189, 197), (191, 271), (192, 2), (193, 130), (193, 206), (195, 3), (197, 193), (198,
   48), (198, 87), (203, 10), (204, 28), (204, 129), (205, 189), (206, 133), (207, 288), (209,
   382), (218, 7), (219, 193), (222, 255), (222, 351), (227, 10), (234, 37), (234, 56), (238,
   59), (239, 40), (240, 33), (240, 106), (244, 23), (249, 107), (251, 67), (253, 8), (253,
   362), (255, 159), (268, 48), (271, 154), (284, 49), (288, 51), (288, 165), (288, 471),
   (289, 2), (297, 360), (302, 80), (303, 75), (306, 93), (319, 67), (320, 28), (323, 151),
   (327, 49), (344, 12), (351, 191), (352, 60), (358, 137), (360, 219), (362, 205), (370, 8),
   (379, 56), (382, 197), (402, 189), (413, 106), (425, 193), (426, 48), (427, 107), (429,
   183), (471, 253), (490, 167), (493, 80), (505, 37), (512, 67), (515, 49), (516, 130), (522,
   12), (531, 63), (543, 222), (555, 209), (558, 60), (559, 8), (622, 191), (642, 78), (657,
   207), (663, 53), (675, 72), (676, 48), (696, 154), (752, 12), (776, 37), (783, 297), (831,
   222), (833, 253), (839, 130), (937, 209), (969, 11), (1021, 53), (1022, 31), (1038, 48),
   (1041, 165), (1121, 154), (1125, 288), (1134, 12), (1167, 120), (1378, 35), (1459, 11),
   (1506, 123), (1593, 72), (2241, 108)]

private theorem certificate :
    (1, 6) ∉ smallCycleBasins ∧
    smallCycles.all (fun p => decide (p ∈ smallCycleBasins)) = true ∧
    smallCycleBasins.all
      (fun p => (predecessors p).all fun q => decide (q ∈ smallCycleBasins)) = true := by
  decide +kernel

/-- A list certificate covering all positive predecessors excludes the listed
cycles whenever the starting pair lies outside the certificate. -/
theorem avoids_of_predecessor_certificate (cycles basin : List (ℕ × ℕ))
    (certificate : (1, 6) ∉ basin ∧
      cycles.all (fun p => decide (p ∈ basin)) = true ∧
      basin.all (fun p => (predecessors p).all fun q => decide (q ∈ basin)) = true)
    (n : ℕ) : (a (n + 1), a (n + 2)) ∉ cycles := by
  have hb (n : ℕ) : 0 < a (n + 1) ∧ 0 < a (n + 2) ∧
      (a (n + 1), a (n + 2)) ∉ basin := by
    induction n with
    | zero => exact ⟨by decide, by decide, certificate.1⟩
    | succ n ih =>
      have he : a (n + 3) = step (a (n + 1) + a (n + 2)) := by
        rw [a, Nat.add_comm]
      change 0 < a (n + 2) ∧ 0 < a (n + 3) ∧
        (a (n + 2), a (n + 3)) ∉ basin
      rw [he]
      refine ⟨ih.2.1, ?_, ?_⟩
      · unfold step
        split
        · omega
        · split <;> omega
      · intro h
        let q := (a (n + 1), a (n + 2))
        have hmem : advance q ∈ basin := h
        have hall := List.all_eq_true.mp certificate.2.2 _ hmem
        have hq := List.all_eq_true.mp hall q (predecessor_complete q ih.1)
        exact ih.2.2 (of_decide_eq_true hq)
  intro h
  exact (hb n).2.2 (of_decide_eq_true (List.all_eq_true.mp certificate.2.1 _ h))

/-- The orbit from (1, 6) never enters either of the two cycles. -/
theorem avoids_small_cycles (n : ℕ) : (a (n + 1), a (n + 2)) ∉ smallCycles :=
  avoids_of_predecessor_certificate smallCycles smallCycleBasins certificate n

end A069198
