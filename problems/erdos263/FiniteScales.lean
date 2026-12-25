import FiniteOperator

/-! Transfer through a common product and descent on the recurring strides. -/
namespace FiniteScales263
open Filter Topology MovingOrder263 FiniteOperator263 StrideSwitch263 AdaptiveWeighted263

def Flat (g : ℕ → ℤ) (W m s : ℕ) : Prop :=
  ∀ j, 8*(W*m) ≤ j → j ≤ 12*(W*m)+10*W → diff g s (2*m) j = 0

def Cover (g : ℕ → ℤ) (S : List ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ m ≤ n, 5*n ≤ 6*m ∧ ∃ s ∈ S, Flat g S.sum m s

theorem transfer {g : ℕ → ℤ} {S : List ℕ} {n m s : ℕ} (hs : s ∈ S)
    (lo : 5*n ≤ 6*m) (hi : m ≤ n) (z : Flat g S.sum m s)
    (i : ℕ) (l : 8*(S.sum*n) ≤ i) (u : i ≤ 8*(S.sum*n)+10*S.sum) :
    op g S (2*n) i = 0 := by
  obtain ⟨T,bd,e⟩ := factor S hs (2*m)
  have a := Nat.mul_le_mul_left S.sum hi
  have b := Nat.mul_le_mul_left S.sum lo
  rw [show S.sum*(5*n)=5*(S.sum*n) by ring,show S.sum*(6*m)=6*(S.sum*m) by ring] at b
  rw [show S.sum*(2*m)=2*(S.sum*m) by ring] at bd
  rw [show 2*n=(2*n-2*m)+2*m by omega,FiniteOperator263.add,e]
  apply support
  intro j jl ju
  rw [width,Nat.mul_sub,show S.sum*(2*n)=2*(S.sum*n) by ring,
      show S.sum*(2*m)=2*(S.sum*m) by ring] at ju
  apply support
  intro k kl ku
  rw [evenOrder]
  exact z k (by omega) (by omega)

theorem common {g : ℕ → ℤ} {S : List ℕ} (pos : ∀ s ∈ S, 0 < s) (w : 0 < S.sum)
    (h : Cover g S) : ∃ r M, ∀ i ≥ M, op g S r i = 0 := by
  obtain ⟨N,t⟩ := eventually_atTop.1 h
  refine ⟨2*N,8*(S.sum*N),fun i hi => overlap g S pos w N ?_ i N le_rfl hi⟩
  intro n hn
  obtain ⟨m,l,r,s,u,z⟩ := t n hn
  exact transfer u r l z

theorem recurring {X : ℕ → ℕ} {S : List ℕ} {s : ℕ}
    (pos : ∀ a ∈ S, 0 < a) (w : 0 < S.sum)
    (h : Cover (fun i => (X i:ℤ)) S)
    (often : ∃ᶠ n in atTop, Flat (fun i => (X i:ℤ)) S.sum n s) : Tail X s := by
  obtain ⟨r,M,u⟩ := common pos w h
  obtain ⟨n,z,l⟩ := (often.and_eventually (eventually_ge_atTop (M+S.sum*r))).exists
  have v : n ≤ S.sum*n := by simpa using Nat.mul_le_mul_right n w
  refine ⟨2*n,8*(S.sum*n),propagate _ (word S r) (positive S pos r) _ ?_ ?_⟩
  · have eq : diff (fun i => (X i:ℤ)) s (2*n) =
        mixed (fun i => (X i:ℤ)) (List.replicate (2*n) s) :=
      funext fun _ => (evenOrder _ _ _ _).symm
    rw [eq,swap]
    intro i hi
    apply support
    intro j lj _
    exact u j (by omega)
  · intro j lj uj
    rw [width] at uj
    exact z j lj (by omega)

theorem selection {X : ℕ → ℕ} {S : List ℕ} (pos : ∀ a ∈ S, 0 < a) (w : 0 < S.sum)
    (h : Cover (fun i => (X i:ℤ)) S) : ∃ s ∈ S, Tail X s := by
  by_contra! no
  have v : ∀ᶠ m in atTop, ∀ s ∈ S.toFinset, ¬ Flat (fun i => (X i:ℤ)) S.sum m s := by
    apply (eventually_all_finset _).mpr
    intro s hs
    apply not_frequently.mp
    exact fun f => no s (List.mem_toFinset.mp hs) (recurring pos w h f)
  obtain ⟨M,t⟩ := eventually_atTop.1 v
  obtain ⟨n,⟨m,_,l,s,u,z⟩,b⟩ := (h.and (eventually_ge_atTop (2*M))).exists
  exact t m (by omega) s (List.mem_toFinset.mpr u) z

#print axioms transfer
#print axioms common
#print axioms recurring
#print axioms selection

open StrideOperators263 (afterZero nextOrder commuteOne)
open OriginScale263

theorem subtractStride (s t : ℕ) (le : s ≤ t) (g : ℕ → ℤ) (a b m : ℕ)
    (u : ∀ j ≥ m, diff g s a j = 0) (v : ∀ j ≥ m, diff g t b j = 0) :
    ∀ j ≥ m, diff g (t-s) (a+b) j = 0 := by
  induction a generalizing g b with
  | zero => exact afterZero _ _ _ _ u
  | succ a ia =>
    induction b generalizing g with
    | zero => exact afterZero _ _ _ _ v
    | succ b ib =>
      have x := ia (span g s) (b+1) (by rw [nextOrder]; exact u) (by
        rw [commuteOne]
        intro j hj
        rw [span,v _ (by omega),v _ hj,sub_zero])
      have y := ib (span g t) (by
        rw [commuteOne]
        intro j hj
        rw [span,u _ (by omega),u _ hj,sub_zero]) (by rw [nextOrder]; exact v)
      rw [commuteOne] at x y
      intro j hj
      have l := x (j+(t-s)) (by omega)
      have r := y j hj
      rw [show a+1+b=a+(b+1) by omega,span] at r
      rw [span,show j+(t-s)+s=j+t by omega] at l
      rw [show a+1+(b+1)=a+(b+1)+1 by omega,diff,span]
      omega

theorem descend {X : ℕ → ℕ} (s t : ℕ) (le : s ≤ t) (u : Tail X s) (v : Tail X t) :
    Tail X (t-s) := by
  obtain ⟨a,m,h⟩ := u
  obtain ⟨b,n,k⟩ := v
  exact ⟨a+b,m+n,subtractStride s t le _ _ _ _ (fun j hj => h j (by omega))
    (fun j hj => k j (by omega))⟩

theorem gcdTail {X : ℕ → ℕ} (s t : ℕ) (u : Tail X s) (v : Tail X t) :
    Tail X (Nat.gcd s t) := by
  generalize e : s+t=n
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    by_cases a : s = 0
    · simpa [a] using v
    by_cases b : t = 0
    · simpa [b] using u
    rcases le_total s t with le|le
    · rw [← Nat.gcd_sub_self_right le]
      exact ih (s+(t-s)) (by omega) s (t-s) u (descend s t le u v) rfl
    · rw [Nat.gcd_comm,← Nat.gcd_sub_self_right le]
      exact ih (t+(s-t)) (by omega) t (s-t) v (descend t s le v u) rfl

theorem allReturns {X : ℕ → ℕ} {S : List ℕ} (pos : ∀ a ∈ S, 0 < a) (w : 0 < S.sum)
    (h : Cover (fun i => (X i:ℤ)) S) (T : List ℕ)
    (ret : ∀ s ∈ T, ∃ᶠ n in atTop, Flat (fun i => (X i:ℤ)) S.sum n s) :
    Tail X (T.foldr Nat.gcd 0) := by
  induction T with
  | nil => exact ⟨1,0,fun j _ => by simp [diff,span]⟩
  | cons s t ih =>
    exact gcdTail s _ (recurring pos w h (ret s (by simp)))
      (ih (fun a ha => ret a (by simp [ha])))

#print axioms subtractStride
#print axioms descend
#print axioms gcdTail
#print axioms allReturns
end FiniteScales263
