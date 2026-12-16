import OMAReductions.R_oeis_a300356_R1

/-! Exact singleton certificates. List the feasible first two coordinates
once, then enumerate the third and recover the last by square root.
Adapted from our A300139 proof. The twelve scaled tests use explicit
pairs of distinct witnesses, following @vavo's desk note #1953271. -/
namespace A300356Bases
open OMA.S_oeis_a300356 OMA.R_oeis_a300356_R1

private def pairs : List (ℕ × ℕ) := [(2, 0), (8, 0), (32, 0), (128, 0), (65, 1), (2, 2), (260, 4), (197, 5), (134, 6), (71, 7), (8, 8), (284, 28), (221, 29), (158, 30), (95, 31), (32, 32), (254, 126), (191, 127), (128, 128)]

private theorem cover : (List.range 8).all (fun k => (List.range 317).all
    (fun y => let x := 2^(2*k+1)-63*y
              decide (x ≤ 316 ∧ y ≤ x) == false || pairs.contains (x,y))) = true := by
  decide +kernel

private theorem mem {x y k : ℕ} (hx : x ≤ 316) (hy : y ≤ x)
    (hk : x+63*y=2^(2*k+1)) : (x,y) ∈ pairs := by
  have b : k < 8 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 15 ≤ 2*k+1)
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp cover k (List.mem_range.mpr b))
    y (List.mem_range.mpr (by omega))
  rw [show 2^(2*k+1)-63*y=x by omega] at h
  simpa [hx,hy] using h

private def test (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) : Bool :=
  pairs.all fun p =>
    let m := n^2 - (p.1*p.1+p.2*p.2)
    if n^2 < p.1*p.1+p.2*p.2 then true else
    (List.range (m.sqrt + 1)).all fun z =>
      let v := m - z*z
      let w := v.sqrt
      if w*w == v && decide (z ≤ w) then decide ((p.1,p.2,z,w) = u) else true


private theorem unique (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) (hn : n ≤ 316)
    (hw : P n u.1 u.2.1 u.2.2.1 u.2.2.2) (ok : test n u = true) : a n = 1 := by
  rw [a,Set.ncard_eq_one]
  refine ⟨u,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hw)⟩
  rintro ⟨x,y,z,w⟩ ⟨eq,hy,le,k,hk⟩
  change x^2+y^2+z^2+w^2=n^2 at eq
  change z ≤ w at le
  have hx : x ≤ 316 := by nlinarith
  have h := List.all_eq_true.mp ok (x,y) (mem hx hy hk)
  have hle : ¬ n^2 < x*x+y*y := by nlinarith
  simp only [hle,if_false] at h
  have hm : n^2-(x*x+y*y) = z*z+w*w := by simp only [sq] at eq ⊢; omega
  have hz : z < (n^2-(x*x+y*y)).sqrt + 1 :=
    Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by rw [hm]; omega))
  have b := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  have hv : n^2-(x*x+y*y)-z*z = w*w := by omega
  change (x,y,z,w) = u
  simpa only [hv,Nat.sqrt_eq,beq_self_eq_true,decide_eq_true le,Bool.and_self,
    if_true,decide_eq_true_eq] using b

private theorem base2 : a 2 = 1 :=
  unique 2 (2, 0, 0, 0) (by decide) ⟨by decide,by decide,by decide,⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base4 : a 4 = 1 :=
  unique 4 (2, 2, 2, 2) (by decide) ⟨by decide,by decide,by decide,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base5 : a 5 = 1 :=
  unique 5 (2, 2, 1, 4) (by decide) ⟨by decide,by decide,by decide,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base6 : a 6 = 1 :=
  unique 6 (2, 0, 4, 4) (by decide) ⟨by decide,by decide,by decide,⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base10 : a 10 = 1 :=
  unique 10 (8, 0, 0, 6) (by decide) ⟨by decide,by decide,by decide,⟨1,rfl⟩⟩ (by decide +kernel)

private theorem base13 : a 13 = 1 :=
  unique 13 (8, 8, 4, 5) (by decide) ⟨by decide,by decide,by decide,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base14 : a 14 = 1 :=
  unique 14 (8, 8, 2, 8) (by decide) ⟨by decide,by decide,by decide,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base22 : a 22 = 1 :=
  unique 22 (8, 8, 10, 16) (by decide) ⟨by decide,by decide,by decide,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base25 : a 25 = 1 :=
  unique 25 (2, 2, 16, 19) (by decide) ⟨by decide,by decide,by decide,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base29 : a 29 = 1 :=
  unique 29 (2, 2, 7, 28) (by decide) ⟨by decide,by decide,by decide,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base30 : a 30 = 1 :=
  unique 30 (8, 8, 14, 24) (by decide) ⟨by decide,by decide,by decide,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base38 : a 38 = 1 :=
  unique 38 (2, 0, 12, 36) (by decide) ⟨by decide,by decide,by decide,⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base46 : a 46 = 1 :=
  unique 46 (32, 32, 2, 8) (by decide) ⟨by decide,by decide,by decide,⟨5,rfl⟩⟩ (by decide +kernel)

private theorem base59 : a 59 = 1 :=
  unique 59 (32, 32, 8, 37) (by decide) ⟨by decide,by decide,by decide,⟨5,rfl⟩⟩ (by decide +kernel)

private theorem base61 : a 61 = 1 :=
  unique 61 (8, 8, 28, 53) (by decide) ⟨by decide,by decide,by decide,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base79 : a 79 = 1 :=
  unique 79 (8, 8, 28, 73) (by decide) ⟨by decide,by decide,by decide,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base91 : a 91 = 1 :=
  unique 91 (2, 2, 23, 88) (by decide) ⟨by decide,by decide,by decide,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base95 : a 95 = 1 :=
  unique 95 (32, 32, 44, 71) (by decide) ⟨by decide,by decide,by decide,⟨5,rfl⟩⟩ (by decide +kernel)

private theorem base101 : a 101 = 1 :=
  unique 101 (2, 2, 28, 97) (by decide) ⟨by decide,by decide,by decide,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base103 : a 103 = 1 :=
  unique 103 (2, 2, 20, 101) (by decide) ⟨by decide,by decide,by decide,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base211 : a 211 = 1 :=
  unique 211 (32, 32, 112, 173) (by decide) ⟨by decide,by decide,by decide,⟨5,rfl⟩⟩ (by decide +kernel)

private theorem base247 : a 247 = 1 :=
  unique 247 (2, 2, 76, 235) (by decide) ⟨by decide,by decide,by decide,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base316 : a 316 = 1 :=
  unique 316 (32, 32, 112, 292) (by decide) ⟨by decide,by decide,by decide,⟨5,rfl⟩⟩ (by decide +kernel)

theorem checked : H1 := by
  constructor
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base2
    · exact base4
    · exact base5
    · exact base6
    · exact base10
    · exact base13
    · exact base14
    · exact base22
    · exact base25
    · exact base29
    · exact base30
    · exact base38
    · exact base46
    · exact base59
    · exact base61
    · exact base79
    · exact base91
    · exact base95
    · exact base101
    · exact base103
    · exact base211
    · exact base247
    · exact base316
  · intro n hn
    apply (Set.one_lt_ncard (finite_reps _)).mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(2, 2, 14, 14),⟨by decide,by decide,by decide,⟨3,rfl⟩⟩,
        (8, 8, 4, 16),⟨by decide,by decide,by decide,⟨4,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 14, 50),⟨by decide,by decide,by decide,⟨3,rfl⟩⟩,
        (32, 32, 16, 20),⟨by decide,by decide,by decide,⟨5,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 34, 94),⟨by decide,by decide,by decide,⟨3,rfl⟩⟩,
        (8, 8, 64, 76),⟨by decide,by decide,by decide,⟨4,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 62, 98),⟨by decide,by decide,by decide,⟨3,rfl⟩⟩,
        (2, 2, 82, 82),⟨by decide,by decide,by decide,⟨3,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 122, 202),⟨by decide,by decide,by decide,⟨3,rfl⟩⟩,
        (128, 128, 32, 148),⟨by decide,by decide,by decide,⟨6,rfl⟩⟩,by decide⟩
    · exact ⟨(134, 6, 138, 150),⟨by decide,by decide,by decide,⟨4,rfl⟩⟩,
        (32, 32, 112, 212),⟨by decide,by decide,by decide,⟨5,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 38, 362),⟨by decide,by decide,by decide,⟨3,rfl⟩⟩,
        (8, 8, 92, 352),⟨by decide,by decide,by decide,⟨4,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 214, 314),⟨by decide,by decide,by decide,⟨3,rfl⟩⟩,
        (128, 128, 176, 284),⟨by decide,by decide,by decide,⟨6,rfl⟩⟩,by decide⟩
    · exact ⟨(386, 2, 46, 110),⟨by decide,by decide,by decide,⟨4,rfl⟩⟩,
        (134, 6, 210, 318),⟨by decide,by decide,by decide,⟨4,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 70, 406),⟨by decide,by decide,by decide,⟨3,rfl⟩⟩,
        (386, 2, 62, 130),⟨by decide,by decide,by decide,⟨4,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 58, 842),⟨by decide,by decide,by decide,⟨3,rfl⟩⟩,
        (758, 118, 98, 338),⟨by decide,by decide,by decide,⟨6,rfl⟩⟩,by decide⟩
    · exact ⟨(386, 2, 290, 862),⟨by decide,by decide,by decide,⟨4,rfl⟩⟩,
        (8, 8, 304, 940),⟨by decide,by decide,by decide,⟨4,rfl⟩⟩,by decide⟩

end A300356Bases

theorem OMA.solution : OMA.R_oeis_a300356_R1.H1 := A300356Bases.checked
