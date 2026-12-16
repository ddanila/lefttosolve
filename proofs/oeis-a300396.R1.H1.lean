import OMAReductions.R_oeis_a300396_R1

/-! The two possible power constraints reduce the candidates to two
tables indexed by a pair of small exponents. The final square root
test and scaled witnesses adapt our A300356 proof. -/
namespace A300396Bases
open OMA.S_oeis_a300396 OMA.R_oeis_a300396_R1

private def pairs : List (ℕ × ℕ) := [(2, 0), (8, 0), (32, 0), (65, 1), (2, 2), (128, 0), (449, 1), (260, 4), (8, 8), (512, 0), (1040, 16), (32, 32), (2, 130), (128, 128), (8, 520), (512, 512)]

private theorem cover : ∀ k : Fin 8, ∀ j : Fin 6,
    let p : ℕ := 2^(2*k.val+1)
    let q : ℕ := 4^j.val
    let x : ℕ := q/2
    let y : ℕ := (p-x)/63
    (decide (2*x=q ∧ x+63*y=p ∧ x ≤ 1774 ∧ y ≤ 1774) == false || pairs.contains (x,y)) = true ∧
    (decide (p-63*q+63*q=p ∧ p-63*q ≤ 1774 ∧ q ≤ 1774) == false || pairs.contains (p-63*q,q)) = true := by
  decide +kernel

private theorem mem {x y k : ℕ} (hx : x ≤ 1774) (hy : y ≤ 1774)
    (ht : (∃ j : ℕ, 2*x=4^j) ∨ (∃ j : ℕ, y=4^j))
    (hk : x+63*y=2^(2*k+1)) : (x,y) ∈ pairs := by
  have b : k < 8 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 17 ≤ 2*k+1)
    omega
  have small (j : ℕ) (e : 4^j ≤ 3548) : j < 6 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 6 ≤ j)
    omega
  rcases ht with ⟨j,hj⟩|⟨j,hj⟩
  · have v := (cover ⟨k,b⟩ ⟨j,small j (by omega)⟩).1
    dsimp only at v
    rw [show 4^j/2=x by omega,show (2^(2*k+1)-x)/63=y by omega] at v
    simpa [hj,hk,hx,hy] using v
  · have v := (cover ⟨k,b⟩ ⟨j,small j (by omega)⟩).2
    dsimp only at v
    rw [← hj,show 2^(2*k+1)-63*y=x by omega] at v
    simpa [hk,hx,hy] using v

private def test (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) : Bool :=
  pairs.all fun p =>
    let m := n^2 - (p.1*p.1+p.2*p.2)
    if n^2 < p.1*p.1+p.2*p.2 then true else
    (List.range (m.sqrt + 1)).all fun z =>
      let v := m - z*z
      let w := v.sqrt
      if w*w == v && decide (z ≤ w) then decide ((p.1,p.2,z,w) = u) else true


private theorem unique (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) (hn : n ≤ 1774)
    (hw : P n u.1 u.2.1 u.2.2.1 u.2.2.2) (ok : test n u = true) : a n = 1 := by
  rw [a,Set.ncard_eq_one]
  refine ⟨u,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hw)⟩
  rintro ⟨x,y,z,w⟩ ⟨eq,le,ht,k,hk⟩
  change x^2+y^2+z^2+w^2=n^2 at eq
  change z ≤ w at le
  have hx : x ≤ 1774 := by nlinarith
  have hy : y ≤ 1774 := by nlinarith
  have h := List.all_eq_true.mp ok (x,y) (mem hx hy ht hk)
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
  unique 2 (2, 0, 0, 0) (by decide) ⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base4 : a 4 = 1 :=
  unique 4 (2, 2, 2, 2) (by decide) ⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base5 : a 5 = 1 :=
  unique 5 (2, 2, 1, 4) (by decide) ⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base6 : a 6 = 1 :=
  unique 6 (2, 0, 4, 4) (by decide) ⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base10 : a 10 = 1 :=
  unique 10 (8, 0, 0, 6) (by decide) ⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨1,rfl⟩⟩ (by decide +kernel)

private theorem base13 : a 13 = 1 :=
  unique 13 (8, 8, 4, 5) (by decide) ⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base14 : a 14 = 1 :=
  unique 14 (8, 8, 2, 8) (by decide) ⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base22 : a 22 = 1 :=
  unique 22 (8, 8, 10, 16) (by decide) ⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base25 : a 25 = 1 :=
  unique 25 (2, 2, 16, 19) (by decide) ⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base29 : a 29 = 1 :=
  unique 29 (2, 2, 7, 28) (by decide) ⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base30 : a 30 = 1 :=
  unique 30 (8, 8, 14, 24) (by decide) ⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base38 : a 38 = 1 :=
  unique 38 (2, 0, 12, 36) (by decide) ⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨0,rfl⟩⟩ (by decide +kernel)

private theorem base46 : a 46 = 1 :=
  unique 46 (32, 32, 2, 8) (by decide) ⟨by decide,by decide,Or.inl ⟨3,rfl⟩,⟨5,rfl⟩⟩ (by decide +kernel)

private theorem base59 : a 59 = 1 :=
  unique 59 (32, 32, 8, 37) (by decide) ⟨by decide,by decide,Or.inl ⟨3,rfl⟩,⟨5,rfl⟩⟩ (by decide +kernel)

private theorem base61 : a 61 = 1 :=
  unique 61 (8, 8, 28, 53) (by decide) ⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base79 : a 79 = 1 :=
  unique 79 (8, 8, 28, 73) (by decide) ⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩ (by decide +kernel)

private theorem base91 : a 91 = 1 :=
  unique 91 (2, 2, 23, 88) (by decide) ⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base95 : a 95 = 1 :=
  unique 95 (32, 32, 44, 71) (by decide) ⟨by decide,by decide,Or.inl ⟨3,rfl⟩,⟨5,rfl⟩⟩ (by decide +kernel)

private theorem base101 : a 101 = 1 :=
  unique 101 (2, 2, 28, 97) (by decide) ⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base103 : a 103 = 1 :=
  unique 103 (2, 2, 20, 101) (by decide) ⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩ (by decide +kernel)

private theorem base1315 : a 1315 = 1 :=
  unique 1315 (512, 512, 61, 1096) (by decide) ⟨by decide,by decide,Or.inl ⟨5,rfl⟩,⟨7,rfl⟩⟩ (by decide +kernel)

private theorem base1774 : a 1774 = 1 :=
  unique 1774 (8, 520, 14, 1696) (by decide) ⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨7,rfl⟩⟩ (by decide +kernel)

theorem checked : H1 := by
  constructor
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact base1315
    · exact base1774
  · intro n hn
    apply (Set.one_lt_ncard (finite_reps _)).mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(2, 2, 14, 14),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,
        (8, 8, 4, 16),⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 14, 50),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,
        (32, 32, 16, 20),⟨by decide,by decide,Or.inl ⟨3,rfl⟩,⟨5,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 34, 94),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,
        (8, 8, 64, 76),⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 62, 98),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,
        (2, 2, 82, 82),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 122, 202),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,
        (2, 130, 34, 194),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨6,rfl⟩⟩,by decide⟩
    · exact ⟨(32, 32, 112, 212),⟨by decide,by decide,Or.inl ⟨3,rfl⟩,⟨5,rfl⟩⟩,
        (2, 130, 14, 206),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨6,rfl⟩⟩,by decide⟩
    · exact ⟨(32, 32, 112, 292),⟨by decide,by decide,Or.inl ⟨3,rfl⟩,⟨5,rfl⟩⟩,
        (2, 130, 34, 286),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨6,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 38, 362),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,
        (8, 8, 92, 352),⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 214, 314),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,
        (2, 130, 170, 314),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨6,rfl⟩⟩,by decide⟩
    · exact ⟨(8, 8, 112, 388),⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩,
        (2, 130, 254, 286),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨6,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 70, 406),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,
        (8, 8, 80, 404),⟨by decide,by decide,Or.inl ⟨2,rfl⟩,⟨4,rfl⟩⟩,by decide⟩
    · exact ⟨(2, 2, 3446, 3974),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,
        (2, 2, 3514, 3914),⟨by decide,by decide,Or.inl ⟨1,rfl⟩,⟨3,rfl⟩⟩,by decide⟩

end A300396Bases

theorem OMA.solution : OMA.R_oeis_a300396_R1.H1 := A300396Bases.checked
