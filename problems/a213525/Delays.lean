import Extended
import Interval

/-!
# Sharp exceptions to a 43-level search

For each of four additional inputs a short list gives one prime per
earlier level, of valuation one or three. The exceptional fifth case
is already handled in Exceptional.lean.
-/
namespace Nonagonal
open OMA.S_oeis_a213525

theorem admissible_of_mem {n : ℕ} {s : ℤ} (h : s ∈ sums n) :
    s ∈ admissible n := by
  obtain ⟨a,b,c,he,rfl⟩ := h
  have E := Exceptional.indices a b c n he
  dsimp only at E
  refine ⟨by omega,by omega,?_⟩
  nlinarith [sq_nonneg ((a:ℤ)-b), sq_nonneg ((b:ℤ)-c), sq_nonneg ((a:ℤ)-c)]

private lemma divides {p : ℕ} (hp : p.Prime) (hm : p%3 = 2)
    (v w : ℤ) (dv : (p:ℤ) ∣ v^2+v*w+w^2) :
    ∃ a b : ℤ, v^2+v*w+w^2 = (p:ℤ)^2*(a^2+a*b+b^2) := by
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := Delay213.inert p hp hm v w dv
  exact ⟨a,b,by ring⟩

private def bad (p : ℕ) (z : ℤ) : Prop :=
  p%3 = 2 ∧ (((p:ℤ) ∣ z ∧ ¬ (p:ℤ)^2 ∣ z) ∨ ((p:ℤ)^3 ∣ z ∧ ¬ (p:ℤ)^4 ∣ z))

private instance (p : ℕ) (z : ℤ) : Decidable (bad p z) := by unfold bad; infer_instance

private theorem forbidden (p : ℕ) (hp : p.Prime) (v w : ℤ)
    (ob : bad p (v^2+v*w+w^2)) : False := by
  rcases ob with ⟨hm,⟨d,h⟩|⟨d,h⟩⟩
  · obtain ⟨a,b,e⟩ := divides hp hm v w d
    exact h ⟨_,e⟩
  · have dv := dvd_trans (dvd_pow_self (p:ℤ) (by decide : 3 ≠ 0)) d
    obtain ⟨a,b,e⟩ := divides hp hm v w dv
    have ne : (p:ℤ)^2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 hp.ne_zero
    rw [e, pow_succ (p:ℤ) 2] at d
    have dp := (mul_dvd_mul_iff_left ne).mp d
    obtain ⟨x,y,g⟩ := divides hp hm a b dp
    apply h
    exact ⟨x^2+x*y+y^2,by rw [e,g]; ring⟩

private def V (u q i : ℤ) : ℤ := 2*q+14*u*i-49*i^2-15*i

theorem exactDelay (n : ℕ) (u q : ℤ) (ps : List ℕ)
    (top : IsGreatest (admissible n) u)
    (e : 6*(n:ℤ)+15*u = 7*u^2+14*q)
    (found : u-7*ps.length ∈ sums n)
    (pr : ∀ p ∈ ps, Nat.Prime p)
    (test : ∀ i : Fin ps.length, bad (ps.getD i.val 0) (V u q i.val / 2)) :
    IsGreatest (sums n) (u-7*ps.length) := by
  refine ⟨found,?_⟩
  intro s hs
  have le : s ≤ u := top.2 (admissible_of_mem hs)
  have su := (admissible_of_mem hs).2.1
  have uu := top.1.2.1
  by_contra! h
  obtain ⟨i,hi⟩ : ∃ i : ℕ, s = u-7*i := ⟨((u-s)/7).toNat,by omega⟩
  have b : i < ps.length := by omega
  have pm : ps.getD i 0 ∈ ps := by simp [List.getD, b]
  obtain ⟨a,b',c,r,rfl⟩ := hs
  have h' := Exceptional.indices _ _ _ _ r
  dsimp only at h'
  rw [hi] at h'
  let v : ℤ := (a:ℤ)-b'
  let w : ℤ := (b':ℤ)-c
  have eq : V u q i = 2*(v^2+v*w+w^2) := by
    unfold V v w
    linarith only [e,h']
  have D : bad (ps.getD i 0) (V u q i / 2) := test ⟨i,b⟩
  rw [eq, Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0)] at D
  exact forbidden _ (pr _ pm) v w D

def delay (n : ℕ) (u d : ℤ) : Prop :=
  IsGreatest (admissible n) u ∧ IsGreatest (sums n) (u-7*d)

private def p1944 : List ℕ :=
  [2,2,23,23,2039,11,29,29,2,2,11,17,14243,821,17,69911,2,2,191,47,257,
   197,47,113,2,2,23,11,17,48131,4271,17,2,2,113,29,29,251,11,8849,2,2,
   173,11]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3000 in
theorem delay44_1944 : delay 4430354 1944 44 := by
  have t : IsGreatest (admissible 4430354) 1944 :=
    greatest (q := 11238) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t,exactDelay _ _ 11238 p1944 t (by decide)
    ⟨248,346,1042,by decide,by decide⟩ ?_ ?_⟩
  · simp only [p1944,List.forall_mem_cons]
    norm_num
  · decide +kernel

private def p2110 : List ℕ :=
  [11,5,17,23,5,197,2,2,149,11,23,5,59,113,2,2,449,17,8237,5,29,5,2,2,5,
   119849,5,71,29,5,2,2,149,11,17,61559,5,3527,2,2,185699,47,11,113,5,719,
   2,2]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3000 in
theorem delay48_2110 : delay 5202368 2110 48 := by
  have t : IsGreatest (admissible 5202368) 2110 :=
    greatest (q := 5797) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t,exactDelay _ _ 5797 p2110 t (by decide)
    ⟨52,827,895,by decide,by decide⟩ ?_ ?_⟩
  · simp only [p2110,List.forall_mem_cons]
    norm_num
  · decide +kernel

private def p2212 : List ℕ :=
  [5,683,5,2,11,5,2,5,29,11,5,2,17,41,2,5,84179,5,8807,2,5,107,2,44273,17,
   5,11,2,141773,17,2,11,5,263,2,2,29,11,2,18047,5,17,5,2]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3000 in
theorem delay44_2212 : delay 5729003 2212 44 := by
  have t : IsGreatest (admissible 5729003) 2212 :=
    greatest (q := 11185) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t,exactDelay _ _ 11185 p2212 t (by decide)
    ⟨124,751,1029,by decide,by decide⟩ ?_ ?_⟩
  · simp only [p2212,List.forall_mem_cons]
    norm_num
  · decide +kernel

private def p2388 : List ℕ :=
  [83,5,5,17,2,2,5,5,17,41,53,5,2,2,191,401,2,29,1061,23,2,2,5,53,33569,
   17,5,5,2,2,165047,5,5,45053,23,47,2,2,383,210101,29,3299,17]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3000 in
theorem delay43_2388 : delay 6684182 2388 43 := by
  have t : IsGreatest (admissible 6684182) 2388 :=
    greatest (q := 15936) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t,exactDelay _ _ 15936 p2388 t (by decide)
    ⟨163,832,1092,by decide,by decide⟩ ?_ ?_⟩
  · simp only [p2388,List.forall_mem_cons]
    norm_num
  · decide +kernel

/-- Delay g means that the greatest actual sum is a full 7g below the
greatest arithmetically admissible sum. -/
def lateList (n : ℕ) (g : ℤ) : Prop :=
  (n = 4430354 ∧ g = 44) ∨ (n = 5202368 ∧ g = 48) ∨
  (n = 5729003 ∧ g = 44) ∨ (n = 6574937 ∧ g = 68) ∨ (n = 6684182 ∧ g = 43)

private theorem classify (n : ℕ) (lo : 4194304 ≤ n) (hi : n < 7886232) :
    (∃ u j : ℤ, IsGreatest (admissible n) u ∧ 0 ≤ j ∧ j ≤ 42 ∧ u-7*j ∈ sums n) ∨
    (∃ u g : ℤ, lateList n g ∧ delay n u g) := by
  obtain ⟨u,q,hu,hq,eq,last,_⟩ := OMA.solveHighest n (by omega)
  have lower : (4194304:ℤ) ≤ n := by omega
  have upper : (n:ℤ) < 7886232 := by omega
  have top : q < 7*u+17 := by nlinarith
  have hl : 1800 ≤ u := by
    by_contra! h
    nlinarith [mul_nonneg hu (show 0 ≤ 1800-u by omega)]
  have he : u ≤ 2600 := by
    by_contra! h
    nlinarith [sq_nonneg (u-2601)]
  have div : 6 ∣ 7*u^2+14*q-15*u := ⟨n,by linarith⟩
  rcases ShortWindow.first43 u q hl he hq top div with five|⟨j,v,w,hj,j42,h⟩
  · right
    rcases five with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at eq
    · rw [show n = 4430354 by omega]
      exact ⟨_,_,.inl ⟨rfl,rfl⟩,delay44_1944⟩
    · rw [show n = 5202368 by omega]
      exact ⟨_,_,.inr (.inl ⟨rfl,rfl⟩),delay48_2110⟩
    · rw [show n = 5729003 by omega]
      exact ⟨_,_,.inr (.inr (.inl ⟨rfl,rfl⟩)),delay44_2212⟩
    · rw [show n = 6574937 by omega]
      exact ⟨2371,68,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))),extreme⟩
    · rw [show n = 6684182 by omega]
      exact ⟨_,_,.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))),delay43_2388⟩
  · left
    obtain ⟨z,_,e,b⟩ := level u q j hl hq top hj (by omega)
    refine ⟨u,j,greatest hu hq eq last,hj,j42,realizes n _ v w (by omega) ?_ ?_⟩
    · nlinarith only [eq,h]
    · linarith only [e,b,h]

theorem delays (n : ℕ) (lo : 4194304 ≤ n) (hi : n < 7886232) (g : ℤ) :
    (42 < g ∧ ∃ u, delay n u g) ↔ lateList n g := by
  constructor
  · rintro ⟨hg,u,h,k⟩
    rcases classify n lo hi with ⟨s,j,top,_,le,mem⟩|⟨s,d,here,hh,kk⟩
    · rw [top.unique h] at mem
      have := k.2 mem
      omega
    · rw [hh.unique h] at kk
      have := k.unique kk
      rwa [show g = d by omega]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨by decide,_,delay44_1944⟩
    · exact ⟨by decide,_,delay48_2110⟩
    · exact ⟨by decide,_,delay44_2212⟩
    · exact ⟨by decide,2371,extreme⟩
    · exact ⟨by decide,_,delay43_2388⟩

/-- @retiredrats proved the norm conditions. Here we pass to the actual greatest
sum of three indices and the greatest admissible sum, for every prescribed gap. -/
theorem arbitrary (L B : ℕ) :
    ∃ n : ℕ, B < n ∧ ∃ u, delay n u L := by
  obtain ⟨n,hn,s,a,ha,le,d,e,b,last,avoid⟩ := Delay213.delay L B
  have top : IsGreatest (admissible n) (s+7*L) := by
    refine ⟨⟨by omega,by omega,b⟩,?_⟩
    rintro r ⟨_,hr,bd⟩
    by_contra! h
    have ge : s+7*L+7 ≤ r := by omega
    have pos : 0 ≤ 7*(r+(s+7*L)+7)-15 := by omega
    nlinarith only [last,bd,mul_nonneg (sub_nonneg.mpr ge) pos]
  refine ⟨n,hn,s+7*L,top,?_⟩
  rw [add_sub_cancel_right]
  refine ⟨readOff n s a 0 (by simpa using e) ⟨by omega,by omega,by omega,by omega⟩,?_⟩
  intro r m
  have hr : r ≤ s+7*L := top.2 (admissible_of_mem m)
  have mod7 := (admissible_of_mem m).2.1
  by_contra! gt
  obtain ⟨j,hj⟩ : ∃ j : ℕ, r = s+7*j := ⟨((r-s)/7).toNat,by omega⟩
  obtain ⟨x,y,z,eq,er⟩ := m
  apply avoid j (by omega) (by omega)
  refine ⟨(x:ℤ)-y,(y:ℤ)-z,?_⟩
  rw [← hj,er]
  exact Exceptional.indices _ _ _ _ eq

end Nonagonal
#print axioms Nonagonal.delays
#print axioms Nonagonal.arbitrary
