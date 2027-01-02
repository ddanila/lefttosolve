import Path

namespace LongPath

open OMA.S_oeis_a304174 CRecord
open OMA.R_oeis_a304174_R1_H2_R1_H2_R2 (half_le)

abbrev record : ℚ := 2^61/(3^32*993)
abbrev bound : ℚ := 2^104/(3^52*2505337)
abbrev keep : ℚ := 1 - (15101/10)/B

theorem unique {n h t k u : ℕ} (a : Reaches n h t) (b : Reaches n k u) :
    h=k ∧ t=u := by
  have e : h+t = k+u := by
    rcases lt_trichotomy (h+t) (k+u) with lt|eq|gt
    · exact (b.2.1 _ lt a.1).elim
    · exact eq
    · exact (a.2.1 _ gt b.1).elim
  have f := a.2.2
  rw [e,b.2.2] at f
  omega

theorem small {n h t} (r : Reaches n h t) (s : n < K) (hn : n%3 ≠ 0) :
    (2:ℚ)^h ≤ bound*3^t*n := by
  obtain ⟨i,j,a,_,b⟩ := sharp s hn
  obtain ⟨rfl,rfl⟩ := unique r a
  exact b

theorem peel {n h t} (r : Reaches n h t) (hn : n ≠ 1) :
    ∃ a b, Reaches (T n) a b ∧ h=a+(if n%2=0 then 1 else 0) ∧
        t=b+(if n%2=0 then 0 else 1) := by
  obtain ⟨s,w,q⟩ := r
  have m : h+t ≠ 0 := by
    intro z
    rw [z,Function.iterate_zero_apply] at s
    contradiction
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero m
  rw [e] at s w q
  rw [Function.iterate_succ_apply] at s
  rw [half_add] at q
  have u := half_le (T n) k
  refine ⟨halvings (T n) k,k-halvings (T n) k,?_,q.symm,?_⟩
  · unfold Reaches
    rw [Nat.add_sub_of_le u]
    refine ⟨s,fun j hj => ?_,rfl⟩
    rw [← Function.iterate_succ_apply]
    exact w _ (by omega)
  · split_ifs at * <;> omega

theorem even_tail {n h t} (r : Reaches n h t) (e : n%2=0) :
    ∃ u, h=u+1 ∧ Reaches (n/2) u t := by
  obtain ⟨a,b,q,f,g⟩ := peel r (by omega)
  simp [T,e] at q f g
  exact ⟨a,f,by rwa [g]⟩

theorem odd_tail {n h t} (r : Reaches n h t) (hn : n ≠ 1) (e : n%2 ≠ 0) :
    ∃ u, t=u+1 ∧ Reaches (3*n+1) h u := by
  obtain ⟨a,b,q,f,g⟩ := peel r hn
  simp [T,e] at q f g
  exact ⟨b,g,by rwa [f]⟩

theorem cut {n h t} (r : Reaches n h t) (hn : n%3 ≠ 0) :
    ∃ y b a i j, Piece n y b a ∧ y < K ∧ y%3 ≠ 0 ∧ Reaches y i j ∧
      h=b+i ∧ t=a.length+j := by
  by_cases s : n < K
  · exact ⟨n,0,[],h,t,.stop n,s,hn,r,by omega,by simp⟩
  by_cases e : n%2=0
  · obtain ⟨u,rfl,q⟩ := even_tail r e
    obtain ⟨y,b,a,i,j,p,f,g,o,d,c⟩ := cut q (by omega)
    exact ⟨y,b+1,a,i,j,.half e p,f,g,o,by omega,c⟩
  · obtain ⟨u,rfl,q⟩ := odd_tail r (by unfold K at s; omega) e
    obtain ⟨y,b,a,i,j,p,f,g,o,d,c⟩ := cut q (by omega)
    exact ⟨y,b,n::a,i,j,.triple (le_of_not_gt s) p,f,g,o,d,by simp; omega⟩
termination_by h+t

/-- The suffix is covered by the signed file. The bound depends only on
the number of odd moves in the prefix, so it is independent of the start. -/
theorem paste {n y b a i j} (p : Piece n y b a) (l : a.length ≤ 2091)
    (r : Reaches y i j) (s : y < K) (hn : y%3 ≠ 0) :
    keep * 2^(b+i) ≤ bound * 3^(a.length+j) * n := by
  have loss : keep ≤ 1 - bill a :=
    sub_le_sub_left ((le_div_iff₀ (by norm_num [B])).mpr (p.spread l)) 1
  have k : 0 ≤ keep := by norm_num [keep,B]
  have z : 0 ≤ bound := by unfold bound; positivity
  have cost : keep * 2^b * y ≤ 3^a.length * n :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right loss (by positivity)) (by positivity)) p.estimate.2.2
  rw [pow_add,pow_add,← mul_assoc]
  calc
    _ ≤ keep * 2^b * (bound * 3^j * y) :=
      mul_le_mul_of_nonneg_left (small r s hn) (by positivity)
    _ = (keep * 2^b * y) * (bound * 3^j) := by ring
    _ ≤ (3^a.length * n) * (bound * 3^j) :=
      mul_le_mul_of_nonneg_right cost (by positivity)
    _ = _ := by ring

theorem short {n h t} (r : Reaches n h t) (hn : n%3 ≠ 0) (l : t ≤ 2091) :
    keep * 2^h ≤ bound * 3^t * n := by
  obtain ⟨y,b,a,i,j,p,f,g,o,d,c⟩ := cut r hn
  rw [d,c]
  exact paste p (by omega) o f g

end LongPath
