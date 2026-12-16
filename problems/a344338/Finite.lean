import Collision

/-! Exact interval checks for A344338 using differences of prefix sums. -/
namespace PowerCollision
open OMA.S_oeis_a344338

private def row (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | d+1 => (d+1)^n :: (row n d).map (fun x => x + (d+1)^n)

private def totals (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | d+1 => row n (d+1) ++ totals n d

-- An exhausted comparison budget leaves the rest unsorted, preserving all entries.
private def weave : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x::xs, y::ys =>
    if x ≤ y then x :: weave k xs (y::ys) else y :: weave k (x::xs) ys

private theorem weave_perm (k : ℕ) (xs ys : List ℕ) : (weave k xs ys).Perm (xs ++ ys) := by
  induction k generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases xs with
    | nil => simp [weave]
    | cons x xs =>
      cases ys with
      | nil => simp [weave]
      | cons y ys =>
        rw [weave]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons y).trans List.perm_middle.symm

private def tree (d n : ℕ) : ℕ → ℕ → List ℕ
  | 0, i => if i ≤ d then row n i else []
  | h+1, i => weave (d*d) (tree d n h (i+2^h)) (tree d n h i)

private def check (n d h : ℕ) : Prop := (tree d n h 1).IsChain (· < ·)
private instance (n d h : ℕ) : Decidable (check n d h) := by unfold check; infer_instance

private theorem tree_perm (d n h i : ℕ) :
    (tree d n h (i+1) ++ totals n (min d i)).Perm (totals n (min d (i+2^h))) := by
  induction h generalizing i with
  | zero =>
    by_cases h : i+1 ≤ d
    · simp [tree,h,min_eq_right (by omega : i ≤ d),totals]
    · simp [tree,h,min_eq_left (by omega : d ≤ i),min_eq_left (by omega : d ≤ i+1)]
  | succ h ih =>
    rw [tree, show i+1+2^h = i+2^h+1 by omega, pow_succ,
      show i+2^h*2 = i+2^h+2^h by omega]
    apply List.Perm.trans ((weave_perm _ _ _).append (List.Perm.refl _))
    rw [List.append_assoc]
    exact ((List.Perm.refl _).append (ih i)).trans (ih (i+2^h))

private theorem uniqueRows {n d h : ℕ} (size : d ≤ 2^h) (hc : check n d h) :
    (totals n d).Nodup := by
  have p := tree_perm d n h 0
  simp only [Nat.zero_add, min_eq_right (Nat.zero_le d),
    min_eq_left size, show totals n 0 = [] by rfl, List.append_nil] at p
  exact p.nodup_iff.mp (List.IsChain.pairwise hc).nodup

private theorem row_mem (n a l : ℕ) (ha : 0 < a) (hl : 0 < l) : B a l n ∈ row n (a+l-1) := by
  induction l with
  | zero => omega
  | succ l ih =>
    cases l with
    | zero =>
      cases a with
      | zero => omega
      | succ a => simp [B,row]
    | succ l =>
      rw [split, show a+(l+1+1)-1 = a+l+1 by omega, row]
      apply List.mem_cons.mpr
      right
      exact List.mem_map.mpr ⟨B a (l+1) n, by simpa using ih (by omega), by simp [B, Nat.add_assoc]⟩

private theorem contained {n x i d : ℕ} (h : i ≤ d) (hx : x ∈ row n i) :
    x ∈ totals n d := by
  induction d with
  | zero => simp [show i = 0 by omega,row] at hx
  | succ d ih =>
    rw [totals,List.mem_append]
    rcases h.eq_or_lt with rfl|lt
    · exact .inl hx
    · exact .inr (ih (by omega))

private theorem separated {n d i j x : ℕ} (nd : (totals n d).Nodup)
    (lt : i < j) (le : j ≤ d) (hi : x ∈ row n i) (hj : x ∈ row n j) : False := by
  induction d with
  | zero => omega
  | succ d ih =>
    obtain ⟨_,tail,dis⟩ := List.nodup_append'.mp nd
    rcases le.eq_or_lt with rfl|h
    · exact List.disjoint_left.mp dis hj (contained (by omega) hi)
    · exact ih tail (by omega)

private theorem endpoint {a l n d : ℕ} (hl : 0 < l) (bound : 10^27 < (d+1)^n)
    (small : B a l n ≤ 10^27) : a+l-1 ≤ d := by
  cases l with
  | zero => omega
  | succ l =>
    rw [split a l 1 n] at small
    have : B (a+l) 1 n = (a+l)^n := by simp [B]
    by_contra! h
    have p := Nat.pow_le_pow_left (by omega : d+1 ≤ a+l) n
    omega

private theorem finite (n d h : ℕ) (size : d ≤ 2^h) (hc : check n d h)
    (bound : 10^27 < (d+1)^n) (N a l b r : ℕ) (small : N ≤ 10^27)
    (h : IsRep n N a l) (h' : IsRep n N b r) : l = r := by
  obtain ⟨ha,hl,h⟩ := h
  obtain ⟨hb,hr,h'⟩ := h'
  change N = B a l n at h
  change N = B b r n at h'
  have eq := h.symm.trans h'
  have rule (x y i j : ℕ) (hx : 0 < x) (xy : x < y) (hi : 2 ≤ i)
      (hj : 2 ≤ j) (e : B x i n = B y j n) (hs : B y j n ≤ 10^27) : False := by
    obtain ⟨u,c,v,hu,hv,sep,_,_,hsub,e⟩ := cancel hx xy hi hj e
    have m := row_mem n x u hx hu
    rw [e] at m
    exact separated (uniqueRows size hc) (by omega : x+u-1 < c+v-1)
      (endpoint hv bound (hsub.trans hs)) m (row_mem n c v (by omega) hv)
  rcases lt_trichotomy a b with ab|ab|ab
  · exact (rule a b l r ha ab hl hr eq (by omega)).elim
  · subst b
    exact le_antisymm (le_of_not_gt fun h => (mono ha h n).ne eq.symm)
      (le_of_not_gt fun h => (mono ha h n).ne eq)
  · exact (rule b a r l hb ab hr hl eq.symm (by omega)).elim

set_option maxRecDepth 200000 in
private theorem checked11 : check 11 284 9 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem checked12 : check 12 177 8 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem checked13 : check 13 119 7 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem checked14 : check 14 84 7 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem checked15 : check 15 63 6 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem checked16 : check 16 48 6 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem checked17 : check 17 38 6 := by decide +kernel

theorem extendedTail (n N a l b r : ℕ) (hn : 11 ≤ n) (small : N ≤ 10^27)
    (h : IsRep n N a l) (h' : IsRep n N b r) : l = r := by
  by_cases high : 18 ≤ n
  · exact tail n N a l b r high small h h'
  interval_cases n
  · exact finite 11 284 9 (by decide) checked11 (by decide) N a l b r small h h'
  · exact finite 12 177 8 (by decide) checked12 (by decide) N a l b r small h h'
  · exact finite 13 119 7 (by decide) checked13 (by decide) N a l b r small h h'
  · exact finite 14 84 7 (by decide) checked14 (by decide) N a l b r small h h'
  · exact finite 15 63 6 (by decide) checked15 (by decide) N a l b r small h h'
  · exact finite 16 48 6 (by decide) checked16 (by decide) N a l b r small h h'
  · exact finite 17 38 6 (by decide) checked17 (by decide) N a l b r small h h'

#print axioms extendedTail
end PowerCollision
