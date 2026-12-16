import OMAReductions.R_oeis_a291150_R2

/-! Exact singleton certificates. Enumerate sorted triples and recover w
from the residual. Each rejected prime candidate has a proper divisor
in the fixed list. Only the surviving witnesses need primality proofs. -/
namespace A291150
open OMA.S_oeis_a291150

private def factors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,67,71,79,103,131,227,449,797,1181,1201,2081,2531,3209]

private def test (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (List.range ((2*n+1).sqrt+1)).all fun z =>
    (List.range (z+1)).all fun y =>
      (List.range (y+1)).all fun x =>
        let m := x*x+y*y+z*z
        if 2*n+1 < m then true else
        let v := 2*n+1-m
        let w := (v/4).sqrt
        if 4*(w*w) == v then
          let p := 2^x+2^y+2^z+1
          decide ((x,y,z,w) = u) || factors.any (fun d => decide (1 < d ∧ d < p ∧ d ∣ p))
        else true

private theorem unique (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ)
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2) (ok : test n u = true) :
    a n = 1 := by
  rw [a,Set.ncard_eq_one]
  refine ⟨u,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hu)⟩
  rintro ⟨x,y,z,w⟩ ⟨e,hx,hy,hp⟩
  change x^2+y^2+z^2+4*w^2=2*n+1 at e
  change x ≤ y at hx
  change y ≤ z at hy
  change (2^x+2^y+2^z+1).Prime at hp
  simp only [sq] at e
  have hz : z ≤ (2*n+1).sqrt := Nat.le_sqrt.mpr (by omega)
  have h := List.all_eq_true.mp ok z (List.mem_range.mpr (Nat.lt_succ_of_le hz))
  have g := List.all_eq_true.mp h y (List.mem_range.mpr (Nat.lt_succ_of_le hy))
  have k := List.all_eq_true.mp g x (List.mem_range.mpr (Nat.lt_succ_of_le hx))
  have b : ¬ 2*n+1 < x*x+y*y+z*z := by omega
  have l : 2*n+1-(x*x+y*y+z*z) = 4*(w*w) := by omega
  have d : 4*(w*w)/4 = w*w := by omega
  simp only [b,if_false,l,d,Nat.sqrt_eq,beq_self_eq_true,if_true,Bool.or_eq_true,
    decide_eq_true_eq,List.any_eq_true] at k
  rcases k with k | ⟨p,_,lo,hi,dvd⟩
  · exact k
  · exact (Nat.not_prime_of_dvd_of_lt dvd lo hi hp).elim

private theorem base0 : a 0 = 1 :=
  unique 0 (0, 0, 1, 0)
    ⟨rfl,by decide,by decide,show Nat.Prime 5 from by decide +kernel⟩ (by decide +kernel)

private theorem base1 : a 1 = 1 :=
  unique 1 (1, 1, 1, 0)
    ⟨rfl,by decide,by decide,show Nat.Prime 7 from by decide +kernel⟩ (by decide +kernel)

private theorem base2 : a 2 = 1 :=
  unique 2 (0, 0, 1, 1)
    ⟨rfl,by decide,by decide,show Nat.Prime 5 from by decide +kernel⟩ (by decide +kernel)

private theorem base3 : a 3 = 1 :=
  unique 3 (1, 1, 1, 1)
    ⟨rfl,by decide,by decide,show Nat.Prime 7 from by decide +kernel⟩ (by decide +kernel)

private theorem base5 : a 5 = 1 :=
  unique 5 (1, 1, 3, 0)
    ⟨rfl,by decide,by decide,show Nat.Prime 13 from by decide +kernel⟩ (by decide +kernel)

private theorem base7 : a 7 = 1 :=
  unique 7 (1, 1, 3, 1)
    ⟨rfl,by decide,by decide,show Nat.Prime 13 from by decide +kernel⟩ (by decide +kernel)

private theorem base11 : a 11 = 1 :=
  unique 11 (1, 3, 3, 1)
    ⟨rfl,by decide,by decide,show Nat.Prime 19 from by decide +kernel⟩ (by decide +kernel)

private theorem base14 : a 14 = 1 :=
  unique 14 (2, 3, 4, 0)
    ⟨rfl,by decide,by decide,show Nat.Prime 29 from by decide +kernel⟩ (by decide +kernel)

private theorem base15 : a 15 = 1 :=
  unique 15 (1, 1, 5, 1)
    ⟨rfl,by decide,by decide,show Nat.Prime 37 from by decide +kernel⟩ (by decide +kernel)

private theorem base21 : a 21 = 1 :=
  unique 21 (1, 1, 5, 2)
    ⟨rfl,by decide,by decide,show Nat.Prime 37 from by decide +kernel⟩ (by decide +kernel)

private theorem base23 : a 23 = 1 :=
  unique 23 (1, 1, 3, 3)
    ⟨rfl,by decide,by decide,show Nat.Prime 13 from by decide +kernel⟩ (by decide +kernel)

private theorem base35 : a 35 = 1 :=
  unique 35 (1, 3, 5, 3)
    ⟨rfl,by decide,by decide,show Nat.Prime 43 from by decide +kernel⟩ (by decide +kernel)

private theorem base41 : a 41 = 1 :=
  unique 41 (1, 3, 3, 4)
    ⟨rfl,by decide,by decide,show Nat.Prime 19 from by decide +kernel⟩ (by decide +kernel)

private theorem base43 : a 43 = 1 :=
  unique 43 (1, 5, 5, 3)
    ⟨rfl,by decide,by decide,show Nat.Prime 67 from by decide +kernel⟩ (by decide +kernel)

private theorem base59 : a 59 = 1 :=
  unique 59 (1, 3, 3, 5)
    ⟨rfl,by decide,by decide,show Nat.Prime 19 from by decide +kernel⟩ (by decide +kernel)

private theorem base71 : a 71 = 1 :=
  unique 71 (1, 5, 9, 3)
    ⟨rfl,by decide,by decide,show Nat.Prime 547 from by decide +kernel⟩ (by decide +kernel)

private theorem base309 : a 309 = 1 :=
  unique 309 (5, 13, 13, 8)
    ⟨rfl,by decide,by decide,show Nat.Prime 16417 from by norm_num⟩ (by decide +kernel)

private theorem base435 : a 435 = 1 :=
  unique 435 (13, 13, 23, 1)
    ⟨rfl,by decide,by decide,show Nat.Prime 8404993 from by norm_num⟩ (by decide +kernel)

end A291150

theorem OMA.solution : OMA.R_oeis_a291150_R2.H1 := by
  intro n hn
  fin_cases hn
  · exact A291150.base0
  · exact A291150.base1
  · exact A291150.base2
  · exact A291150.base3
  · exact A291150.base5
  · exact A291150.base7
  · exact A291150.base11
  · exact A291150.base14
  · exact A291150.base15
  · exact A291150.base21
  · exact A291150.base23
  · exact A291150.base35
  · exact A291150.base41
  · exact A291150.base43
  · exact A291150.base59
  · exact A291150.base71
  · exact A291150.base309
  · exact A291150.base435
