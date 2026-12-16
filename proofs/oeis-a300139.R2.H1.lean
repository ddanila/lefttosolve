import OMAReductions.R_oeis_a300139_R2

/-!
For n ≤ 9080 the first two coordinates are below 96. Check a list of
admissible pairs once, then inspect the possible third coordinates.
The fourth coordinate is determined by the remaining square.
-/
namespace A300139Bases

open OMA.S_oeis_a300139 OMA.R_oeis_a300139_R2

private def pairs : List (ℕ × ℕ) := [(0, 0),
  (1, 0),
  (1, 1),
  (3, 1),
  (3, 4),
  (4, 0),
  (4, 4),
  (7, 1),
  (7, 4),
  (7, 9),
  (9, 0),
  (9, 9),
  (10, 5),
  (10, 8),
  (10, 12),
  (10, 13),
  (12, 4),
  (12, 16),
  (13, 1),
  (13, 9),
  (13, 16),
  (16, 0),
  (16, 16),
  (19, 4),
  (19, 9),
  (19, 25),
  (21, 1),
  (21, 16),
  (21, 25),
  (25, 0),
  (25, 25),
  (27, 9),
  (27, 36),
  (28, 4),
  (28, 16),
  (28, 36),
  (31, 1),
  (31, 25),
  (31, 36),
  (36, 0),
  (36, 36),
  (37, 9),
  (37, 16),
  (37, 49),
  (39, 4),
  (39, 25),
  (39, 49),
  (40, 13),
  (40, 20),
  (40, 32),
  (40, 37),
  (40, 45),
  (40, 48),
  (40, 52),
  (40, 53),
  (43, 1),
  (43, 36),
  (43, 49),
  (48, 16),
  (48, 64),
  (49, 0),
  (49, 9),
  (49, 25),
  (49, 49),
  (49, 64),
  (52, 4),
  (52, 36),
  (52, 64),
  (57, 1),
  (57, 49),
  (57, 64),
  (61, 16),
  (61, 25),
  (61, 81),
  (63, 9),
  (63, 36),
  (63, 81),
  (64, 0),
  (64, 64),
  (67, 4),
  (67, 49),
  (67, 81),
  (73, 1),
  (73, 64),
  (73, 81),
  (75, 25),
  (76, 16),
  (76, 36),
  (79, 9),
  (79, 49),
  (81, 0),
  (81, 81),
  (84, 4),
  (84, 64),
  (90, 12),
  (90, 45),
  (90, 72),
  (90, 93),
  (91, 1),
  (91, 25),
  (91, 36),
  (91, 81),
  (93, 16),
  (93, 49)]

private def sqB (v : ℕ) : Bool := v.sqrt * v.sqrt == v

private lemma sqB_of {v : ℕ} (h : IsSquare v) : sqB v = true := by
  obtain ⟨k,rfl⟩ := h
  simp [sqB,Nat.sqrt_eq]

private def admissible (x y : ℕ) : Bool :=
  decide (3*y ≤ 4*x) && sqB (4*x-3*y) && (sqB (10*x) || sqB y)

set_option maxHeartbeats 4000000 in
private theorem cover : (List.range 96).all (fun x => (List.range 96).all
    (fun y => !admissible x y || pairs.contains (x,y))) = true := by decide +kernel

private lemma mem {x y : ℕ} (hx : x < 96) (hy : y < 96)
    (ht : IsSquare (4*(x:ℤ)-3*y)) (hs : IsSquare (10*x) ∨ IsSquare y) :
    (x,y) ∈ pairs := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp cover x (List.mem_range.mpr hx))
    y (List.mem_range.mpr hy)
  obtain ⟨k,hk⟩ := ht
  have l := mul_self_nonneg k
  have he : 4*x-3*y = k.natAbs*k.natAbs := by
    rw [← Int.natAbs_mul, ← hk]
    omega
  have h : admissible x y = true := by
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
    exact ⟨⟨by omega,sqB_of ⟨_,he⟩⟩,hs.imp sqB_of sqB_of⟩
  simpa [h] using v

private def test (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) : Bool :=
  pairs.all fun p =>
    let m := n - (p.1*p.1+p.2*p.2)
    if n < p.1*p.1+p.2*p.2 then true else
    (List.range (m.sqrt + 1)).all fun z =>
      let v := m - z*z
      let w := v.sqrt
      if w*w == v && decide (z ≤ w) then decide ((p.1,p.2,z,w) = u) else true

private theorem unique (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) (hn : n ≤ 9080)
    (hw : u.1^2+u.2.1^2+u.2.2.1^2+u.2.2.2^2=n ∧ u.2.2.1 ≤ u.2.2.2 ∧
      IsSquare (4*(u.1:ℤ)-3*u.2.1) ∧ (IsSquare (10*u.1) ∨ IsSquare u.2.1))
    (ok : test n u = true) : a n = 1 := by
  rw [count_set,Set.ncard_eq_one]
  refine ⟨u,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hw)⟩
  rintro ⟨x,y,z,w⟩ ⟨eq,le,ht,hs⟩
  change x^2+y^2+z^2+w^2=n at eq
  change z ≤ w at le
  have hx : x < 96 := by nlinarith
  have hy : y < 96 := by nlinarith
  have h := List.all_eq_true.mp ok (x,y) (mem hx hy ht hs)
  have hle : ¬ n < x*x+y*y := by nlinarith
  simp only [hle,if_false] at h
  have hm : n-(x*x+y*y) = z*z+w*w := by rw [sq,sq,sq,sq] at eq; omega
  have hz : z < (n-(x*x+y*y)).sqrt + 1 :=
    Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by rw [hm]; omega))
  have a := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  have hv : n-(x*x+y*y)-z*z = w*w := by omega
  change (x,y,z,w) = u
  simpa only [hv,Nat.sqrt_eq,beq_self_eq_true,decide_eq_true le,Bool.and_self,
    if_true,decide_eq_true_eq] using a

private theorem base0 : a 0 = 1 :=
  unique 0 (0,0,0,0) (by decide)
    ⟨rfl,by decide,⟨0,by norm_num⟩,Or.inl ⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base7 : a 7 = 1 :=
  unique 7 (1,1,1,2) (by decide)
    ⟨rfl,by decide,⟨1,by norm_num⟩,Or.inr ⟨1,rfl⟩⟩ (by decide +kernel)

private theorem base8 : a 8 = 1 :=
  unique 8 (0,0,2,2) (by decide)
    ⟨rfl,by decide,⟨0,by norm_num⟩,Or.inl ⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base13 : a 13 = 1 :=
  unique 13 (0,0,2,3) (by decide)
    ⟨rfl,by decide,⟨0,by norm_num⟩,Or.inl ⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base22 : a 22 = 1 :=
  unique 22 (1,1,2,4) (by decide)
    ⟨rfl,by decide,⟨1,by norm_num⟩,Or.inr ⟨1,rfl⟩⟩ (by decide +kernel)

private theorem base23 : a 23 = 1 :=
  unique 23 (3,1,2,3) (by decide)
    ⟨rfl,by decide,⟨3,by norm_num⟩,Or.inr ⟨1,rfl⟩⟩ (by decide +kernel)

private theorem base24 : a 24 = 1 :=
  unique 24 (4,0,2,2) (by decide)
    ⟨rfl,by decide,⟨4,by norm_num⟩,Or.inr ⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base31 : a 31 = 1 :=
  unique 31 (1,1,2,5) (by decide)
    ⟨rfl,by decide,⟨1,by norm_num⟩,Or.inr ⟨1,rfl⟩⟩ (by decide +kernel)

private theorem base44 : a 44 = 1 :=
  unique 44 (3,1,3,5) (by decide)
    ⟨rfl,by decide,⟨3,by norm_num⟩,Or.inr ⟨1,rfl⟩⟩ (by decide +kernel)

private theorem base56 : a 56 = 1 :=
  unique 56 (4,0,2,6) (by decide)
    ⟨rfl,by decide,⟨4,by norm_num⟩,Or.inr ⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base71 : a 71 = 1 :=
  unique 71 (3,1,5,6) (by decide)
    ⟨rfl,by decide,⟨3,by norm_num⟩,Or.inr ⟨1,rfl⟩⟩ (by decide +kernel)

private theorem base79 : a 79 = 1 :=
  unique 79 (7,1,2,5) (by decide)
    ⟨rfl,by decide,⟨5,by norm_num⟩,Or.inr ⟨1,rfl⟩⟩ (by decide +kernel)

private theorem base88 : a 88 = 1 :=
  unique 88 (4,0,6,6) (by decide)
    ⟨rfl,by decide,⟨4,by norm_num⟩,Or.inr ⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base109 : a 109 = 1 :=
  unique 109 (0,0,3,10) (by decide)
    ⟨rfl,by decide,⟨0,by norm_num⟩,Or.inl ⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base120 : a 120 = 1 :=
  unique 120 (4,0,2,10) (by decide)
    ⟨rfl,by decide,⟨4,by norm_num⟩,Or.inr ⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base152 : a 152 = 1 :=
  unique 152 (4,0,6,10) (by decide)
    ⟨rfl,by decide,⟨4,by norm_num⟩,Or.inr ⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base184 : a 184 = 1 :=
  unique 184 (10,8,2,4) (by decide)
    ⟨rfl,by decide,⟨4,by norm_num⟩,Or.inl ⟨10,rfl⟩⟩ (by decide +kernel)

private theorem base472 : a 472 = 1 :=
  unique 472 (12,16,6,6) (by decide)
    ⟨rfl,by decide,⟨0,by norm_num⟩,Or.inr ⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base1912 : a 1912 = 1 :=
  unique 1912 (28,16,14,26) (by decide)
    ⟨rfl,by decide,⟨8,by norm_num⟩,Or.inr ⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base6008 : a 6008 = 1 :=
  unique 6008 (12,16,42,62) (by decide)
    ⟨rfl,by decide,⟨0,by norm_num⟩,Or.inr ⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base9080 : a 9080 = 1 :=
  unique 9080 (10,12,0,94) (by decide)
    ⟨rfl,by decide,⟨2,by norm_num⟩,Or.inl ⟨10,rfl⟩⟩ (by decide +kernel)

theorem bases : H1 := by
  intro n hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact base0
  · exact base7
  · exact base8
  · exact base13
  · exact base22
  · exact base23
  · exact base24
  · exact base31
  · exact base44
  · exact base56
  · exact base71
  · exact base79
  · exact base88
  · exact base109
  · exact base120
  · exact base152
  · exact base184
  · exact base472
  · exact base1912
  · exact base6008
  · exact base9080

/-- Every listed base has exactly one representation at every scale. -/
theorem family (k m : ℕ)
    (hm : m ∈ ({0,7,8,13,22,23,24,31,44,56,71,79,88,109,120,152,184,472,1912,6008,9080} : Finset ℕ)) :
    a (16^k*m) = 1 := (powers k m).trans (bases m hm)

end A300139Bases

theorem OMA.solution : OMA.R_oeis_a300139_R2.H1 := A300139Bases.bases
