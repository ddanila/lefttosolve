import OMAReductions.R_oeis_a301303_R1
open OMA.S_oeis_a301303 OMA.R_oeis_a301303_R1

namespace A301303

private theorem triple {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A ≠ B ∧ A^2+B^2=p^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,e⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have ns : ∀ t : ℕ, t^2 ≠ p := by
    intro t ht
    rw [sq] at ht
    have d := (Nat.dvd_prime hp).mp (show t ∣ p from ⟨t,ht.symm⟩)
    have := hp.two_le
    rcases d with rfl | rfl <;> nlinarith
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro eq; subst u; apply ns v; simpa using e)
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro eq; subst v; apply ns u; simpa using e)
  let A := ((u:ℤ)^2 - v^2).natAbs
  have rel : A + v^2 = u^2 ∨ A + u^2 = v^2 := by
    unfold A
    zify
    rcases le_total ((u:ℤ)^2) (v^2) with l|l
    · rw [abs_of_nonpos (by linarith)]; right; ring
    · rw [abs_of_nonneg (by linarith)]; left; ring
  refine ⟨A,2*u*v,by omega,by positivity,?_,?_⟩
  · rw [mul_assoc]; omega
  · rw [← e]
    unfold A
    zify
    rw [sq_abs]
    ring

private theorem pair {p A B z w : ℕ} (ha : 0 < A) (hb : 0 < B)
    (ab : A ≠ B) (norm : A^2+B^2=p^2) (zw : z ≤ w) (hw : 0 < w) :
    ∃ Z W : ℕ, Z ≤ W ∧ Z^2+W^2=p^2*(z^2+w^2) ∧ (Z ≠ p*z ∨ W ≠ p*w) := by
  have big : p < A+B := by nlinarith
  have aux : ∀ a b : ℕ, a^2+b^2=p^2 → 0 < b → p < a+b → a*z+b*w ≠ p*w →
      ∃ Z W : ℕ, Z ≤ W ∧ Z^2+W^2=p^2*(z^2+w^2) ∧ (Z ≠ p*z ∨ W ≠ p*w) := by
    intro a b eq pos lt ne
    let D := ((a:ℤ)*w-b*z).natAbs
    have gt : p*z < a*z+b*w := by
      by_cases hz : z = 0
      · subst z; simpa using Nat.mul_pos pos hw
      nlinarith [Nat.mul_lt_mul_of_pos_right lt (Nat.pos_of_ne_zero hz)]
    have id : D^2+(a*z+b*w)^2=p^2*(z^2+w^2) := by
      rw [← eq]
      unfold D
      zify
      rw [sq_abs]
      ring
    rcases le_total D (a*z+b*w) with l|l
    · exact ⟨_,_,l,id,Or.inr ne⟩
    · exact ⟨_,_,l,by rw [add_comm]; exact id,Or.inl gt.ne'⟩
  by_cases e : A*z+B*w = p*w
  · apply aux B A (by rwa [add_comm]) ha (by omega)
    intro f
    rcases lt_or_eq_of_le zw with l|l
    · rcases lt_or_gt_of_ne ab with t|t <;> nlinarith
    · subst z; nlinarith
  exact aux A B norm hb big e

theorem rotate {n x y z w p : ℕ} (hp : p.Prime) (h : p % 4 = 1)
    (rep : P n x y z w) (hw : 0 < w) : 1 < a (p^6*n) := by
  obtain ⟨A,B,ha,hb,ab,norm⟩ := triple hp h
  obtain ⟨e,hx,hz,k,m,hk,hm,eq⟩ := rep
  obtain ⟨Z,W,le,id,ne⟩ := pair ha hb ab norm hz hw
  have pos := hp.pos
  have lift : ∀ r s : ℕ, r ≤ s → r^2+s^2=p^2*(z^2+w^2) →
      P (p^6*n) (p^3*x) (p^3*y) (p^2*r) (p^2*s) := by
    intro r s l t
    refine ⟨?_,Nat.mul_le_mul_left _ hx,Nat.mul_le_mul_left _ l,k,p^2*m,hk,by positivity,?_⟩
    · rw [← e]
      linear_combination p^4*t
    · linear_combination p^6*eq
  apply (Set.one_lt_ncard (finite_reps _)).mpr
  refine ⟨(p^3*x,p^3*y,p^2*Z,p^2*W),lift Z W le id,
    (p^3*x,p^3*y,p^2*(p*z),p^2*(p*w)),lift _ _ (Nat.mul_le_mul_left p hz) (by ring),?_⟩
  intro t
  simp only [Prod.mk.injEq, true_and] at t
  have pos2 : 0 < p^2 := by positivity
  exact ne.elim (fun f => f (Nat.eq_of_mul_eq_mul_left pos2 t.1))
    (fun f => f (Nat.eq_of_mul_eq_mul_left pos2 t.2))

theorem seeds {p n : ℕ} (hp : p.Prime) (h : p % 4 = 1)
    (hn : n ∈ ([2,3,7,115,151,219,267,1151,1367] : List ℕ)) : 1 < a (p^6*n) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rotate (x:=1) (y:=0) (z:=0) (w:=1) hp h
      ⟨rfl,by decide,by decide,0,1,by decide,by decide,rfl⟩ (by decide)
  · exact rotate (x:=1) (y:=0) (z:=1) (w:=1) hp h
      ⟨rfl,by decide,by decide,0,1,by decide,by decide,rfl⟩ (by decide)
  · exact rotate (x:=2) (y:=1) (z:=1) (w:=1) hp h
      ⟨rfl,by decide,by decide,0,3,by decide,by decide,rfl⟩ (by decide)
  · exact rotate (x:=3) (y:=3) (z:=4) (w:=9) hp h
      ⟨rfl,by decide,by decide,0,6,by decide,by decide,rfl⟩ (by decide)
  · exact rotate (x:=2) (y:=1) (z:=5) (w:=11) hp h
      ⟨rfl,by decide,by decide,0,3,by decide,by decide,rfl⟩ (by decide)
  · exact rotate (x:=1) (y:=0) (z:=7) (w:=13) hp h
      ⟨rfl,by decide,by decide,0,1,by decide,by decide,rfl⟩ (by decide)
  · exact rotate (x:=3) (y:=1) (z:=1) (w:=16) hp h
      ⟨rfl,by decide,by decide,2,2,by decide,by decide,rfl⟩ (by decide)
  · exact rotate (x:=7) (y:=3) (z:=2) (w:=33) hp h
      ⟨rfl,by decide,by decide,2,4,by decide,by decide,rfl⟩ (by decide)
  · exact rotate (x:=17) (y:=5) (z:=18) (w:=27) hp h
      ⟨rfl,by decide,by decide,2,6,by decide,by decide,rfl⟩ (by decide)

#print axioms seeds
end A301303
