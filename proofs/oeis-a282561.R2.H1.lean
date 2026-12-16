import OMAReductions.R_oeis_a282561_R2

/-!
For n ≤ 2559 the first two coordinates are below 51. Check a list of
admissible pairs once, then inspect the possible third coordinates.
The fourth coordinate is determined by the remaining square.
-/
namespace A282561Bases

open OMA.S_oeis_a282561 OMA.R_oeis_a282561_R2

private def pairs : List (ℕ × ℕ) := [(0, 0),
  (1, 1),
  (1, 2),
  (2, 0),
  (2, 3),
  (2, 4),
  (3, 2),
  (3, 5),
  (3, 6),
  (4, 4),
  (4, 7),
  (4, 8),
  (5, 1),
  (5, 6),
  (5, 9),
  (5, 10),
  (6, 3),
  (6, 8),
  (6, 11),
  (6, 12),
  (7, 5),
  (7, 10),
  (7, 13),
  (7, 14),
  (8, 0),
  (8, 7),
  (8, 12),
  (8, 15),
  (8, 16),
  (9, 2),
  (9, 9),
  (9, 14),
  (9, 17),
  (9, 18),
  (10, 4),
  (10, 11),
  (10, 16),
  (10, 19),
  (10, 20),
  (11, 6),
  (11, 13),
  (11, 18),
  (11, 21),
  (11, 22),
  (12, 8),
  (12, 15),
  (12, 20),
  (12, 23),
  (12, 24),
  (13, 1),
  (13, 10),
  (13, 17),
  (13, 22),
  (13, 25),
  (13, 26),
  (14, 3),
  (14, 12),
  (14, 19),
  (14, 24),
  (14, 27),
  (14, 28),
  (15, 5),
  (15, 14),
  (15, 21),
  (15, 26),
  (15, 29),
  (15, 30),
  (16, 7),
  (16, 16),
  (16, 23),
  (16, 28),
  (16, 31),
  (16, 32),
  (17, 9),
  (17, 18),
  (17, 25),
  (17, 30),
  (17, 33),
  (17, 34),
  (18, 0),
  (18, 11),
  (18, 20),
  (18, 27),
  (18, 32),
  (18, 35),
  (18, 36),
  (19, 2),
  (19, 13),
  (19, 22),
  (19, 29),
  (19, 34),
  (19, 37),
  (19, 38),
  (20, 4),
  (20, 15),
  (20, 24),
  (20, 31),
  (20, 36),
  (20, 39),
  (20, 40),
  (21, 6),
  (21, 17),
  (21, 26),
  (21, 33),
  (21, 38),
  (21, 41),
  (21, 42),
  (22, 8),
  (22, 19),
  (22, 28),
  (22, 35),
  (22, 40),
  (22, 43),
  (22, 44),
  (23, 10),
  (23, 21),
  (23, 30),
  (23, 37),
  (23, 42),
  (23, 45),
  (23, 46),
  (24, 12),
  (24, 23),
  (24, 32),
  (24, 39),
  (24, 44),
  (24, 47),
  (24, 48),
  (25, 1),
  (25, 14),
  (25, 25),
  (25, 34),
  (25, 41),
  (25, 46),
  (25, 49),
  (25, 50),
  (26, 3),
  (26, 16),
  (26, 27),
  (26, 36),
  (26, 43),
  (26, 48),
  (27, 5),
  (27, 18),
  (27, 29),
  (27, 38),
  (27, 45),
  (27, 50),
  (28, 7),
  (28, 20),
  (28, 31),
  (28, 40),
  (28, 47),
  (29, 9),
  (29, 22),
  (29, 33),
  (29, 42),
  (29, 49),
  (30, 11),
  (30, 24),
  (30, 35),
  (30, 44),
  (31, 13),
  (31, 26),
  (31, 37),
  (31, 46),
  (32, 0),
  (32, 15),
  (32, 28),
  (32, 39),
  (32, 48),
  (33, 2),
  (33, 17),
  (33, 30),
  (33, 41),
  (33, 50),
  (34, 4),
  (34, 19),
  (34, 32),
  (34, 43),
  (35, 6),
  (35, 21),
  (35, 34),
  (35, 45),
  (36, 8),
  (36, 23),
  (36, 36),
  (36, 47),
  (37, 10),
  (37, 25),
  (37, 38),
  (37, 49),
  (38, 12),
  (38, 27),
  (38, 40),
  (39, 14),
  (39, 29),
  (39, 42),
  (40, 16),
  (40, 31),
  (40, 44),
  (41, 1),
  (41, 18),
  (41, 33),
  (41, 46),
  (42, 3),
  (42, 20),
  (42, 35),
  (42, 48),
  (43, 5),
  (43, 22),
  (43, 37),
  (43, 50),
  (44, 7),
  (44, 24),
  (44, 39),
  (45, 9),
  (45, 26),
  (45, 41),
  (46, 11),
  (46, 28),
  (46, 43),
  (47, 13),
  (47, 30),
  (47, 45),
  (48, 15),
  (48, 32),
  (48, 47),
  (49, 17),
  (49, 34),
  (49, 49),
  (50, 0),
  (50, 19),
  (50, 36)]

private def sqB (v : ℕ) : Bool := v.sqrt * v.sqrt == v

private lemma sqB_of {v : ℕ} (h : IsSquare v) : sqB v = true := by
  obtain ⟨k,rfl⟩ := h
  simp [sqB,Nat.sqrt_eq]

private def admissible (x y : ℕ) : Bool :=
  decide (y ≤ 2*x) && sqB (2*x-y)

set_option maxHeartbeats 4000000 in
private theorem cover : (List.range 51).all (fun x => (List.range 51).all
    (fun y => !admissible x y || pairs.contains (x,y))) = true := by decide +kernel

private lemma mem {x y : ℕ} (hx : x < 51) (hy : y < 51)
    (ht : IsSquare (2*(x:ℤ)-y)) :
    (x,y) ∈ pairs := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp cover x (List.mem_range.mpr hx))
    y (List.mem_range.mpr hy)
  obtain ⟨k,hk⟩ := ht
  have l := mul_self_nonneg k
  have he : 2*x-y = k.natAbs*k.natAbs := by
    rw [← Int.natAbs_mul, ← hk]
    omega
  have h : admissible x y = true := by
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega,sqB_of ⟨_,he⟩⟩
  simpa [h] using v

private def test (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) : Bool :=
  pairs.all fun p =>
    let m := n - (p.1*p.1+p.2*p.2)
    if n < p.1*p.1+p.2*p.2 then true else
    (List.range (m.sqrt + 1)).all fun z =>
      let v := m - z*z
      let w := v.sqrt
      if w*w == v && sqB (4*z^2+724*z*w+w^2) then decide ((p.1,p.2,z,w) = u) else true

private theorem unique (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) (hn : n ≤ 2559)
    (hw : P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (ok : test n u = true) : a n = 1 := by
  unfold a
  rw [Set.ncard_eq_one]
  refine ⟨u,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hw)⟩
  rintro ⟨x,y,z,w⟩ ⟨eq,ht,hs⟩
  change x^2+y^2+z^2+w^2=n at eq
  change IsSquare (4*z^2+724*z*w+w^2) at hs
  have hx : x < 51 := by nlinarith
  have hy : y < 51 := by nlinarith
  have h := List.all_eq_true.mp ok (x,y) (mem hx hy ht)
  have hle : ¬ n < x*x+y*y := by nlinarith
  simp only [hle,if_false] at h
  have hm : n-(x*x+y*y) = z*z+w*w := by rw [sq,sq,sq,sq] at eq; omega
  have hz : z < (n-(x*x+y*y)).sqrt + 1 :=
    Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by rw [hm]; omega))
  have a := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  have hv : n-(x*x+y*y)-z*z = w*w := by omega
  change (x,y,z,w) = u
  simpa only [hv,Nat.sqrt_eq,beq_self_eq_true,sqB_of hs,Bool.and_self,
    if_true,decide_eq_true_eq] using a

private theorem base0 : a 0 = 1 :=
  unique 0 (0,0,0,0) (by decide)
    ⟨rfl,⟨0,by norm_num⟩,⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base7 : a 7 = 1 :=
  unique 7 (1,2,1,1) (by decide)
    ⟨rfl,⟨0,by norm_num⟩,⟨27,rfl⟩⟩ (by decide +kernel)

private theorem base19 : a 19 = 1 :=
  unique 19 (1,1,1,4) (by decide)
    ⟨rfl,⟨1,by norm_num⟩,⟨54,rfl⟩⟩ (by decide +kernel)

private theorem base67 : a 67 = 1 :=
  unique 67 (4,7,1,1) (by decide)
    ⟨rfl,⟨1,by norm_num⟩,⟨27,rfl⟩⟩ (by decide +kernel)

private theorem base191 : a 191 = 1 :=
  unique 191 (9,2,5,9) (by decide)
    ⟨rfl,⟨4,by norm_num⟩,⟨181,rfl⟩⟩ (by decide +kernel)

private theorem base235 : a 235 = 1 :=
  unique 235 (7,13,1,4) (by decide)
    ⟨rfl,⟨1,by norm_num⟩,⟨54,rfl⟩⟩ (by decide +kernel)

private theorem base265 : a 265 = 1 :=
  unique 265 (4,7,10,10) (by decide)
    ⟨rfl,⟨1,by norm_num⟩,⟨270,rfl⟩⟩ (by decide +kernel)

private theorem base347 : a 347 = 1 :=
  unique 347 (8,7,15,3) (by decide)
    ⟨rfl,⟨3,by norm_num⟩,⟨183,rfl⟩⟩ (by decide +kernel)

private theorem base888 : a 888 = 1 :=
  unique 888 (14,12,8,22) (by decide)
    ⟨rfl,⟨4,by norm_num⟩,⟨358,rfl⟩⟩ (by decide +kernel)

private theorem base2559 : a 2559 = 1 :=
  unique 2559 (26,3,5,43) (by decide)
    ⟨rfl,⟨7,by norm_num⟩,⟨397,rfl⟩⟩ (by decide +kernel)

theorem bases : OMA.R_oeis_a282561_R2.H1 := by
  intro n hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact base0
  · exact base7
  · exact base19
  · exact base67
  · exact base191
  · exact base235
  · exact base265
  · exact base347
  · exact base888
  · exact base2559

/-- Every listed base has exactly one representation at every scale. -/
theorem family (k m : ℕ)
    (hm : m ∈ ({0,7,19,67,191,235,265,347,888,2559} : Finset ℕ)) :
    a (16^k*m) = 1 := (powers k m).trans (bases m hm)

end A282561Bases

theorem OMA.solution : OMA.R_oeis_a282561_R2.H1 := A282561Bases.bases
