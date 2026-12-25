import StrideExcursions

/-! Products of signed differences. Support is controlled by the sum of the lags. -/
namespace FiniteOperator263
open MovingOrder263

def word (S : List ℕ) : ℕ → List ℕ
  | 0 => []
  | r+1 => S ++ word S r

def op (g : ℕ → ℤ) (S : List ℕ) (r : ℕ) := mixed g (word S r)

theorem width (S : List ℕ) (r : ℕ) : (word S r).sum = S.sum*r := by
  induction r with
  | zero => simp [word]
  | succ r ih => simp [word,ih,Nat.mul_succ,add_comm]

theorem append (g : ℕ → ℤ) (a b : List ℕ) :
    mixed g (a++b) = mixed (mixed g b) a := by
  induction a with
  | nil => rfl
  | cons l a ih => funext i; simp only [List.cons_append,mixed,ih]

theorem swap (g : ℕ → ℤ) (a b : List ℕ) :
    mixed (mixed g a) b = mixed (mixed g b) a := by
  have move (f : ℕ → ℤ) (l : ℕ) (t : List ℕ) :
      mixed (fun j => f j - f (j+l)) t = fun j => mixed f t j - mixed f t (j+l) := by
    induction t with
    | nil => rfl
    | cons k t ih =>
      funext i
      simp only [mixed,ih,add_assoc,show k+l=l+k from Nat.add_comm _ _]
      ring
  induction a with
  | nil => rfl
  | cons l a ih =>
    change mixed (fun j => mixed g a j - mixed g a (j+l)) b = _
    rw [move,ih]
    rfl

theorem add (g : ℕ → ℤ) (S : List ℕ) (a b : ℕ) :
    op g S (a+b) = op (op g S b) S a := by
  have e : word S (a+b) = word S a ++ word S b := by
    induction a with
    | zero => simp [word]
    | succ a ih => rw [Nat.succ_add,word,word,ih,List.append_assoc]
  unfold op
  rw [e,append]

theorem factor (S : List ℕ) {s : ℕ} (hs : s ∈ S) (r : ℕ) :
    ∃ T : List ℕ, T.sum ≤ S.sum*r ∧ ∀ g : ℕ → ℤ,
      op g S r = mixed (mixed g (List.replicate r s)) T := by
  obtain ⟨a,b,e⟩ := List.append_of_mem hs
  subst S
  induction r with
  | zero => exact ⟨[],by simp,fun _ => rfl⟩
  | succ r ih =>
    obtain ⟨T,bd,h⟩ := ih
    refine ⟨a++b++T,?_,?_⟩
    · rw [Nat.mul_succ]
      simp only [List.sum_append,List.sum_cons] at *
      omega
    intro g
    rw [show r+1=1+r by omega,add]
    rw [show 1+r=r+1 by omega,List.replicate_succ,h]
    have z (f : ℕ → ℤ) : mixed f (s::b) = mixed (mixed f [s]) b := by
      rw [swap]
      rfl
    unfold op
    rw [show word (a++s::b) 1 = a++s::b by simp [word],append,z,
      swap _ T [s],append,append]
    rfl

theorem support (g : ℕ → ℤ) (T : List ℕ) (i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+T.sum → g j = 0) : mixed g T i = 0 := by
  induction T generalizing i with
  | nil => exact h i le_rfl (by simp)
  | cons l t ih =>
    rw [List.sum_cons] at h
    rw [mixed,ih i (fun j a b => h j a (by omega)),
        ih (i+l) (fun j a b => h j (by omega) (by omega)),sub_zero]

theorem endpoint (g : ℕ → ℤ) (T : List ℕ) (pos : ∀ s ∈ T, 0 < s) (i : ℕ)
    (z : mixed g T i = 0) (h : ∀ j, i ≤ j → j < i+T.sum → g j = 0) :
    g (i+T.sum) = 0 := by
  induction T generalizing i with
  | nil => exact z
  | cons l t ih =>
    have p := pos l (by simp)
    rw [List.sum_cons,← Nat.add_assoc] at h ⊢
    rw [mixed,support g t i (fun j a b => h j a (by omega)),zero_sub,neg_eq_zero] at z
    exact ih (fun s u => pos s (by simp [u])) _ z (fun j a b => h j (by omega) b)

theorem positive (S : List ℕ) (pos : ∀ s ∈ S, 0 < s) (r : ℕ) :
    ∀ s ∈ word S r, 0 < s := by
  induction r with
  | zero => simp [word]
  | succ r ih =>
    intro s h
    rw [word,List.mem_append] at h
    exact h.elim (pos s) (ih s)

theorem propagate (g : ℕ → ℤ) (T : List ℕ) (pos : ∀ s ∈ T, 0 < s) (m : ℕ)
    (z : ∀ i ≥ m, mixed g T i = 0) (h : ∀ j, m ≤ j → j < m+T.sum → g j = 0) :
    ∀ j ≥ m, g j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases sm : j < m+T.sum
    · exact h j hj sm
    have e := endpoint g T pos (j-T.sum) (z _ (by omega))
      (fun t a b => ih t (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at e

theorem overlap (g : ℕ → ℤ) (S : List ℕ) (pos : ∀ s ∈ S, 0 < s) (w : 0 < S.sum)
    (N : ℕ) (block : ∀ n ≥ N, ∀ j, 8*(S.sum*n) ≤ j → j ≤ 8*(S.sum*n)+10*S.sum →
      op g S (2*n) j = 0) (j n : ℕ) (hn : N ≤ n) (hj : 8*(S.sum*n) ≤ j) :
    op g S (2*n) j = 0 := by
  induction j using Nat.strong_induction_on generalizing n with
  | h j ih =>
    by_cases sm : j ≤ 8*(S.sum*n)+10*S.sum
    · exact block n hn j hj sm
    have v := ih (j-2*S.sum) (by omega) (n+1) (by omega) (by rw [Nat.mul_succ]; omega)
    rw [show 2*(n+1)=2+2*n by omega,add] at v
    have t := endpoint _ _ (positive S pos 2) _ v (fun k a b => by
      rw [width] at b
      exact ih k (by omega) n hn (by omega))
    rwa [width,show j-2*S.sum+S.sum*2=j by omega] at t

#print axioms width
#print axioms append
#print axioms swap
#print axioms add
#print axioms factor
#print axioms support
#print axioms endpoint
#print axioms positive
#print axioms propagate
#print axioms overlap
end FiniteOperator263
