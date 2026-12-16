import Growth

namespace FourSquares
open OMA.S_oeis_a282226

private lemma residues (x : ℕ) :
    (x % 2 = 0 ∧ (x^2 % 8 = 0 ∨ x^2 % 8 = 4)) ∨
    (x % 2 = 1 ∧ x^2 % 8 = 1) := by
  have h : x^2 % 8 = (x%8)^2 % 8 := Nat.pow_mod x 2 8
  have b := Nat.mod_lt x (by decide : 0 < 8)
  generalize he : x % 8 = a at h b
  interval_cases a <;> norm_num at h <;> omega

private lemma halve {x y z w n : ℕ} (h : x^2+y^2+z^2+w^2 = 4*n)
    (e : n%2 = 0 ∨ x%2 = 0) :
    ∃ a b c d : ℕ, x=2*a ∧ y=2*b ∧ z=2*c ∧ w=2*d ∧ a^2+b^2+c^2+d^2=n := by
  have par : x%2=0 ∧ y%2=0 ∧ z%2=0 ∧ w%2=0 := by
    have := residues x
    have := residues y
    have := residues z
    have := residues w
    omega
  refine ⟨x/2,y/2,z/2,w/2, by omega,by omega,by omega,by omega,?_⟩
  have eq (a : ℕ) (ha : a%2=0) : a^2 = 4*(a/2)^2 := by
    calc
      _ = (2*(a/2))^2 := congrArg (· ^ 2) (by omega)
      _ = _ := by ring
  rw [eq x par.1,eq y par.2.1,eq z par.2.2.1,eq w par.2.2.2] at h
  omega

private lemma square4 (n : ℕ) : IsSquare (4*n) ↔ IsSquare n := by
  constructor
  · rintro ⟨v,hv⟩
    have h : v^2 = 4*n := by rw [sq,hv]
    have := residues v
    obtain ⟨k,hk⟩ : ∃ k, v = 2*k := ⟨v/2,by omega⟩
    rw [hk] at hv
    exact ⟨k,by nlinarith⟩
  · rintro ⟨v,rfl⟩
    exact ⟨2*v,by ring⟩

theorem exact_scale (m : ℕ) : r (16*m) = r m := by
  have im : scale 2 '' reps m = reps (16*m) := by
    ext ⟨x,y,z,w⟩
    constructor
    · rintro ⟨⟨a,b,c,d⟩,⟨h,le,s,t⟩,eq⟩
      simp only [scale, Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      change a^2+b^2+c^2+d^2 = m at h
      refine ⟨?_,Nat.mul_le_mul_left _ le,(square4 a).mpr s,?_⟩
      · simp only; rw [← h]; ring
      · convert (square4 (a+24*b)).mpr t using 1
        simp only; ring
    · rintro ⟨h,le,s,t⟩
      change x^2+y^2+z^2+w^2 = 16*m at h
      change IsSquare x at s
      obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl,ha⟩ := halve (n:=4*m) (by omega : x^2+y^2+z^2+w^2 = 4*(4*m)) (Or.inl (by omega))
      have ea : a%2=0 := by
        obtain ⟨v,hv⟩ := s
        rw [← sq] at hv
        have := residues v
        omega
      obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,hi⟩ := halve ha (Or.inr ea)
      simp only at le s t
      refine ⟨(i,j,k,l),⟨hi,?_,(square4 i).mp ?_,(square4 (i+24*j)).mp ?_⟩,?_⟩
      · change k ≤ l; omega
      · convert s using 1; ring
      · convert t using 1; ring
      · simp only [scale, Prod.mk.injEq]; omega
  change (reps (16*m)).ncard = (reps m).ncard
  rw [← im]
  apply Set.ncard_image_of_injective
  rintro ⟨a,b,c,d⟩ ⟨i,j,k,l⟩ h
  simp only [scale,Prod.mk.injEq] at *
  omega

end FourSquares
#print axioms FourSquares.exact_scale

namespace FourSquares
open OMA.S_oeis_a282226

theorem primitive (m : ℕ) (hm : 0 < m) :
    ∃ b e : ℕ, 0 < b ∧ ¬ 16 ∣ b ∧ m = 16^e*b ∧ r m = r b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : 16 ∣ m
    · obtain ⟨k,rfl⟩ := h
      obtain ⟨b,e,hb,nd,eq,hr⟩ := ih k (by omega) (by omega)
      exact ⟨b,e+1,hb,nd,by rw [pow_succ',mul_assoc,← eq],(exact_scale k).trans hr⟩
    · exact ⟨m,0,hm,h,by simp,rfl⟩

theorem arbitrarily_large (m : ℕ) (hm : 0 < m) (B : ℕ) :
    ∃ k : ℕ, B < k ∧ r k = r m := by
  induction B with
  | zero => exact ⟨m,hm,rfl⟩
  | succ B ih =>
    obtain ⟨k,hk,h⟩ := ih
    exact ⟨16*k,by omega,(exact_scale k).trans h⟩

private lemma zero_count : r 0 = 1 := by
  have eq : reps 0 = {(0,0,0,0)} := by
    ext ⟨x,y,z,w⟩
    simp [reps, and_assoc]
    aesop
  change (reps 0).ncard = 1
  rw [eq,Set.ncard_singleton]

theorem tail_iff (n : ℕ) (hn : 1 < n) :
    (∃ m, r m = n) ↔ ∃ b : ℕ, 0 < b ∧ ¬ 16 ∣ b ∧ r b = n := by
  constructor
  · rintro ⟨m,h⟩
    have hm : 0 < m := by
      by_contra! h0
      rw [show m = 0 by omega, zero_count] at h
      omega
    obtain ⟨b,_,hb,nd,_,hr⟩ := primitive m hm
    exact ⟨b,hb,nd,hr.symm.trans h⟩
  · rintro ⟨b,_,_,h⟩
    exact ⟨b,h⟩

end FourSquares
#print axioms FourSquares.tail_iff
#print axioms FourSquares.arbitrarily_large
