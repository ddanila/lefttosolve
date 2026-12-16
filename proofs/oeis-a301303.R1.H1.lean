import OMAReductions.R_oeis_a301303_R1

/-! Recover x from the weighted norm, then w from the ordinary norm.
The last square root test adapts our A300356 proof. -/
namespace A301303Bases
open OMA.S_oeis_a301303 OMA.R_oeis_a301303_R1

private def pairs : List (ℕ × ℕ) := [(1, 0), (2, 0), (2, 1), (3, 1), (3, 3), (4, 0), (4, 2), (6, 2), (6, 6), (7, 3), (8, 0), (8, 4), (12, 4), (12, 12), (14, 6), (15, 3), (16, 0), (16, 8), (17, 5), (19, 4), (24, 8), (24, 24), (27, 0), (28, 12), (29, 1), (30, 6), (32, 0), (32, 16), (34, 10), (35, 31)]

private theorem cover : (List.range 37).all (fun y =>
    (List.range 3).all (fun k => (List.range 32).all fun m =>
      let v := 2^k*m^3
      let x := Nat.sqrt (v-23*y^2)
      if 0 < m ∧ y ≤ x ∧ x ≤ 36 ∧ x^2+23*y^2=v then pairs.contains (x,y)
      else true)) = true := by decide +kernel

private theorem mem {x y k m : ℕ} (hx : x ≤ 36) (hy : y ≤ x)
    (hk : k ≤ 2) (hm : 0 < m) (he : x^2+23*y^2=2^k*m^3) :
    (x,y) ∈ pairs := by
  have b : m < 32 := by
    by_contra! h
    have hu := Nat.pow_le_pow_left (by omega : 32 ≤ m) 3
    have hv : m^3 ≤ 2^k*m^3 := Nat.le_mul_of_pos_left _ (by positivity)
    have h1 := Nat.pow_le_pow_left hx 2
    have h2 := Nat.pow_le_pow_left (hy.trans hx) 2
    omega
  have q := List.all_eq_true.mp cover y (List.mem_range.mpr (by omega))
  have r := List.all_eq_true.mp q k (List.mem_range.mpr (by omega))
  have s := List.all_eq_true.mp r m (List.mem_range.mpr b)
  have e : Nat.sqrt (2^k*m^3-23*y^2) = x := by rw [← he,Nat.add_sub_cancel,sq,Nat.sqrt_eq]
  simpa only [e,hm,hy,hx,he,and_self,if_true,List.contains_iff_mem] using s

private def test (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) : Bool :=
  pairs.all fun p =>
    let m := n - (p.1*p.1+p.2*p.2)
    if n < p.1*p.1+p.2*p.2 then true else
    (List.range (m.sqrt + 1)).all fun z =>
      let v := m - z*z
      let w := v.sqrt
      if w*w == v && decide (z ≤ w) then decide ((p.1,p.2,z,w) = u) else true


private theorem unique (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) (hn : n ≤ 1367)
    (hw : P n u.1 u.2.1 u.2.2.1 u.2.2.2) (ok : test n u = true) : a n = 1 := by
  rw [a,Set.ncard_eq_one]
  refine ⟨u,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hw)⟩
  rintro ⟨x,y,z,w⟩ ⟨eq,hy,le,k,m,hk,hm0,he⟩
  change x^2+y^2+z^2+w^2=n at eq
  change z ≤ w at le
  have hx : x ≤ 36 := by nlinarith
  have h := List.all_eq_true.mp ok (x,y) (mem hx hy hk hm0 he)
  have hle : ¬ n < x*x+y*y := by nlinarith
  simp only [hle,if_false] at h
  have hm : n-(x*x+y*y) = z*z+w*w := by simp only [sq] at eq ⊢; omega
  have hz : z < (n-(x*x+y*y)).sqrt + 1 :=
    Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by rw [hm]; omega))
  have b := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  have hv : n-(x*x+y*y)-z*z = w*w := by omega
  change (x,y,z,w) = u
  simpa only [hv,Nat.sqrt_eq,beq_self_eq_true,decide_eq_true le,Bool.and_self,
    if_true,decide_eq_true_eq] using b


private theorem base1 : a 1 = 1 :=
  unique 1 (1, 0, 0, 0) (by decide) ⟨by decide,by decide,by decide,⟨0,1,by decide,by decide,rfl⟩⟩ (by decide +kernel)

private theorem base2 : a 2 = 1 :=
  unique 2 (1, 0, 0, 1) (by decide) ⟨by decide,by decide,by decide,⟨0,1,by decide,by decide,rfl⟩⟩ (by decide +kernel)

private theorem base4 : a 4 = 1 :=
  unique 4 (2, 0, 0, 0) (by decide) ⟨by decide,by decide,by decide,⟨2,1,by decide,by decide,rfl⟩⟩ (by decide +kernel)

private theorem base3 : a 3 = 1 :=
  unique 3 (1, 0, 1, 1) (by decide) ⟨by decide,by decide,by decide,⟨0,1,by decide,by decide,rfl⟩⟩ (by decide +kernel)

private theorem base7 : a 7 = 1 :=
  unique 7 (2, 1, 1, 1) (by decide) ⟨by decide,by decide,by decide,⟨0,3,by decide,by decide,rfl⟩⟩ (by decide +kernel)

private theorem base115 : a 115 = 1 :=
  unique 115 (3, 3, 4, 9) (by decide) ⟨by decide,by decide,by decide,⟨0,6,by decide,by decide,rfl⟩⟩ (by decide +kernel)

private theorem base151 : a 151 = 1 :=
  unique 151 (2, 1, 5, 11) (by decide) ⟨by decide,by decide,by decide,⟨0,3,by decide,by decide,rfl⟩⟩ (by decide +kernel)

private theorem base219 : a 219 = 1 :=
  unique 219 (1, 0, 7, 13) (by decide) ⟨by decide,by decide,by decide,⟨0,1,by decide,by decide,rfl⟩⟩ (by decide +kernel)

private theorem base267 : a 267 = 1 :=
  unique 267 (3, 1, 1, 16) (by decide) ⟨by decide,by decide,by decide,⟨2,2,by decide,by decide,rfl⟩⟩ (by decide +kernel)

private theorem base1151 : a 1151 = 1 :=
  unique 1151 (7, 3, 2, 33) (by decide) ⟨by decide,by decide,by decide,⟨2,4,by decide,by decide,rfl⟩⟩ (by decide +kernel)

private theorem base1367 : a 1367 = 1 :=
  unique 1367 (17, 5, 18, 27) (by decide) ⟨by decide,by decide,by decide,⟨2,6,by decide,by decide,rfl⟩⟩ (by decide +kernel)

theorem checked : H1 := by
  constructor
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact base1
    · exact base2
    · exact base4
    · exact base3
    · exact base7
    · exact base115
    · exact base151
    · exact base219
    · exact base267
    · exact base1151
    · exact base1367
  · intro n hn
    apply (Set.one_lt_ncard (finite_reps _)).mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(2, 0, 2, 2),⟨by decide,by decide,by decide,⟨2,1,by decide,by decide,rfl⟩⟩,
        (3, 1, 1, 1),⟨by decide,by decide,by decide,⟨2,2,by decide,by decide,rfl⟩⟩,by decide⟩
    · exact ⟨(3, 1, 3, 3),⟨by decide,by decide,by decide,⟨2,2,by decide,by decide,rfl⟩⟩,
        (3, 3, 1, 3),⟨by decide,by decide,by decide,⟨0,6,by decide,by decide,rfl⟩⟩,by decide⟩
    · exact ⟨(3, 1, 3, 21),⟨by decide,by decide,by decide,⟨2,2,by decide,by decide,rfl⟩⟩,
        (3, 1, 15, 15),⟨by decide,by decide,by decide,⟨2,2,by decide,by decide,rfl⟩⟩,by decide⟩
    · exact ⟨(3, 3, 15, 19),⟨by decide,by decide,by decide,⟨0,6,by decide,by decide,rfl⟩⟩,
        (4, 2, 10, 22),⟨by decide,by decide,by decide,⟨2,3,by decide,by decide,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 0, 14, 26),⟨by decide,by decide,by decide,⟨2,1,by decide,by decide,rfl⟩⟩,
        (3, 1, 5, 29),⟨by decide,by decide,by decide,⟨2,2,by decide,by decide,rfl⟩⟩,by decide⟩
    · exact ⟨(3, 1, 23, 23),⟨by decide,by decide,by decide,⟨2,2,by decide,by decide,rfl⟩⟩,
        (6, 2, 2, 32),⟨by decide,by decide,by decide,⟨1,4,by decide,by decide,rfl⟩⟩,by decide⟩
    · exact ⟨(3, 1, 25, 63),⟨by decide,by decide,by decide,⟨2,2,by decide,by decide,rfl⟩⟩,
        (3, 3, 19, 65),⟨by decide,by decide,by decide,⟨0,6,by decide,by decide,rfl⟩⟩,by decide⟩
    · exact ⟨(3, 1, 47, 57),⟨by decide,by decide,by decide,⟨2,2,by decide,by decide,rfl⟩⟩,
        (3, 3, 11, 73),⟨by decide,by decide,by decide,⟨0,6,by decide,by decide,rfl⟩⟩,by decide⟩

end A301303Bases

theorem OMA.solution : OMA.R_oeis_a301303_R1.H1 := A301303Bases.checked
