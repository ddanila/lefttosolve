import OMAReductions.R_oeis_a208059_R1
import Mathlib

namespace SignedTrail
open OMA.S_oeis_a208059

private def check : ℕ → ℤ × List ℤ → Bool
  | 0, _ => false
  | k+1, s => s.1 == 0 || decide (37 ≤ s.2.length) || check k (step s)

private lemma initial : ∀ n ∈ List.range 343, check 100 (state n 0) = true := by
  apply List.all_eq_true.mp
  decide +kernel

private lemma advance (n t : ℕ) : state n (t+1) = step (state n t) :=
  Function.iterate_succ_apply' _ _ _

private def mass (q : List ℤ) := (q.map Int.natAbs).sum

private lemma plus (a b : List ℤ) : mass (a ++ b) = mass a + mass b := by
  simp [mass]

private lemma word {x : ℤ} (hx : x ≠ 0) :
    0 < (sdigits x).length ∧ 0 < mass (sdigits x) ∧
    (10 ≤ x.natAbs → 2 ≤ (sdigits x).length) := by
  have ne : x.natAbs ≠ 0 := by omega
  have nd : Nat.digits 10 x.natAbs ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ne
  have len : (sdigits x).length = (Nat.digits 10 x.natAbs).length := by simp [sdigits,hx]
  rw [len]
  refine ⟨List.length_pos_iff.mpr nd,?_,?_⟩
  · have nz := Nat.getLast_digit_ne_zero 10 ne
    have e := List.head?_reverse (l:=Nat.digits 10 x.natAbs)
    rw [List.getLast?_eq_some_getLast nd] at e
    unfold mass
    rw [sdigits,if_neg hx]
    cases he : (Nat.digits 10 x.natAbs).reverse with
    | nil => simp_all
    | cons a l =>
      rw [he] at e
      change 0 < ((a : ℤ) * Int.sign x).natAbs + _
      have : (a : ℤ) * Int.sign x ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (show a ≠ 0 by grind)
        · simp [hx]
      omega
  · intro h
    by_contra! h'
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) x.natAbs).mp (show
      (Nat.digits 10 x.natAbs).length ≤ 1 by omega)
    omega

private def pos (q : List ℤ) := ∀ d ∈ q, 0 ≤ d
private def neg (q : List ℤ) := ∀ d ∈ q, d ≤ 0

private lemma positive {x : ℤ} (h : 0 < x) : pos (sdigits x) := by
  simp [pos,sdigits,h.ne',Int.sign_eq_one_of_pos h]; grind

private lemma negative {x : ℤ} (h : x < 0) : neg (sdigits x) := by
  simp [neg,sdigits,h.ne,Int.sign_eq_neg_one_of_neg h]; grind

private def turn (x : ℤ) (q : List ℤ) :=
  ∃ a b, q = a ++ b ∧
    ((0 < x ∧ neg a ∧ pos b) ∨ (x < 0 ∧ pos a ∧ neg b))

private lemma update {x d : ℤ} {q : List ℤ} (h : turn x (d::q)) (hne : x-d ≠ 0) :
    turn (x-d) (q ++ sdigits (x-d)) := by
  obtain ⟨a,b,e,h⟩ := h
  cases a with
  | nil =>
    simp only [List.nil_append] at e
    subst b
    rcases h with ⟨_,_,p⟩|⟨_,_,p⟩
    · have hp : pos q := fun z hz => p z (List.mem_cons_of_mem _ hz)
      rcases lt_or_gt_of_ne hne with t|t
      · exact ⟨q,_,rfl,Or.inr ⟨t,hp,negative t⟩⟩
      · have := positive t
        exact ⟨[],_,rfl,Or.inl ⟨t,by simp [neg],by simp [pos] at *; grind⟩⟩
    · have hp : neg q := fun z hz => p z (List.mem_cons_of_mem _ hz)
      rcases lt_or_gt_of_ne hne with t|t
      · have := negative t
        exact ⟨[],_,rfl,Or.inr ⟨t,by simp [pos],by simp [neg] at *; grind⟩⟩
      · exact ⟨q,_,rfl,Or.inl ⟨t,hp,positive t⟩⟩
  | cons c a =>
    simp only [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨a,b ++ _,List.append_assoc _ _ _,?_⟩
    rcases h with ⟨hx,ha,hb⟩|⟨hx,ha,hb⟩
    · have hd := ha d (by simp)
      have t : 0 < x-d := by omega
      have := positive t
      left
      simp [pos,neg] at *
      grind
    · have hd := ha d (by simp)
      have t : x-d < 0 := by omega
      have := negative t
      right
      simp [pos,neg] at *
      grind

private lemma readBlock {n t : ℕ} (a b : List ℤ) (e : (state n t).2 = a ++ b) :
    (state n (t+a.length)).1 = (state n t).1 - a.sum := by
  induction a generalizing t b with
  | nil => simp
  | cons d a ih =>
    have u : state n (t+1) = ((state n t).1-d,(a ++ b) ++ sdigits ((state n t).1-d)) := by
      rw [advance]
      conv => lhs; arg 1; rw [← Prod.mk.eta (p := state n t),e]
      rfl
    have h := ih (t:=t+1) (b ++ sdigits ((state n t).1-d)) (by rw [u];exact List.append_assoc _ _ _)
    rw [List.length_cons,show t+(a.length+1) = t+1+a.length by omega,h,List.sum_cons,u]
    simp only
    omega

private lemma oneSign (q : List ℤ) (h : pos q ∨ neg q) : mass q = q.sum.natAbs := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    have e : mass (a::q) = a.natAbs + mass q := by simp [mass]
    rw [e,List.sum_cons]
    rcases h with h|h
    · simp only [pos,List.forall_mem_cons] at h
      have := List.sum_nonneg h.2
      rw [ih (Or.inl h.2)]
      omega
    · simp only [neg,List.forall_mem_cons] at h
      have : q.sum ≤ 0 := by
        have e : ∀ l : List ℤ, neg l → l.sum ≤ 0 := by
          intro l
          induction l <;> simp [neg] at *; grind
        exact e _ h.2
      rw [ih (Or.inr h.2)]
      omega

private lemma blockBound {n t M : ℕ} (ht : turn (state n t).1 (state n t).2)
    (quiet : ∀ i ≤ (state n t).2.length, (state n (t+i)).1.natAbs ≤ M) :
    mass (state n t).2 ≤ 4*M := by
  obtain ⟨a,b,e,h⟩ := ht
  have ha := readBlock a b e
  have hab := readBlock (a++b) [] (n:=n) (t:=t) (by simpa using e)
  rw [List.sum_append] at hab
  rw [e] at quiet ⊢
  have x := quiet 0 (by omega)
  have y := quiet a.length (by simp)
  have z := quiet (a++b).length le_rfl
  rw [Nat.add_zero] at x
  rw [plus,oneSign a (by tauto),oneSign b (by tauto)]
  omega

private lemma digitBound (x : ℤ) : ∀ d ∈ sdigits x, d ≤ 9 := by
  intro d hd
  unfold sdigits at hd
  split at hd
  · simp at hd;omega
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    change a ∈ (List.flatMap (fun i : ℕ => [(i : ℤ)]) (Nat.digits 10 x.natAbs).reverse) at ha
    obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
    obtain rfl : a = (i : ℤ) := List.mem_singleton.mp ha
    have := Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hi)
    rcases lt_trichotomy x 0 with h|h|h
    · rw [Int.sign_eq_neg_one_of_neg h];simp
    · simp [h]
    · rw [Int.sign_eq_one_of_pos h];simp;omega

private lemma evolve {n : ℕ} (nz : ∀ j, (state n j).1 ≠ 0) (t : ℕ) :
    0 < (state n t).2.length ∧ turn (state n t).1 (state n t).2 ∧
    ∀ d ∈ (state n t).2, d ≤ 9 := by
  induction t with
  | zero =>
    have h : (n : ℤ) ≠ 0 := nz 0
    exact ⟨(word h).1,⟨[],_,rfl,Or.inl ⟨by change 0 < (n : ℤ);omega,by simp [neg],
      positive (by omega : 0 < (n : ℤ))⟩⟩,digitBound _⟩
  | succ t ih =>
    have h := nz (t+1)
    rw [advance] at h ⊢
    generalize he : state n t = s at ih h ⊢
    obtain ⟨x,q⟩ := s
    cases q with
    | nil => simp at ih
    | cons d q =>
      change x-d ≠ 0 at h
      refine ⟨?_,update ih.2.1 h,?_⟩
      · change 0 < (q ++ sdigits (x-d)).length
        rw [List.length_append]
        exact Nat.add_pos_right _ (word h).1
      · intro z hz
        rcases List.mem_append.mp hz with m|m
        · exact ih.2.2 z (List.mem_cons_of_mem _ m)
        · exact digitBound _ _ m

private lemma transition {n : ℕ} (nz : ∀ j, (state n j).1 ≠ 0) (t : ℕ) :
    (state n (t+1)).2 = (state n t).2.tail ++ sdigits (state n (t+1)).1 ∧
    (state n t).1 - 9 ≤ (state n (t+1)).1 := by
  have ev := evolve nz t
  rw [advance]
  generalize he : state n t = s at ev ⊢
  cases s with
  | mk x q =>
    cases q with
    | nil => simp at ev
    | cons d q =>
      have hd := ev.2.2 d (by simp)
      exact ⟨rfl,by change x-9 ≤ x-d;omega⟩

private lemma grows {n : ℕ} (nz : ∀ j, (state n j).1 ≠ 0) :
    Monotone (fun t => (state n t).2.length) ∧
    ∀ t, 10 ≤ (state n (t+1)).1.natAbs →
      (state n t).2.length < (state n (t+1)).2.length := by
  have h (t : ℕ) := (word (nz (t+1)))
  constructor
  · apply monotone_nat_of_le_succ
    intro t
    simp only [(transition nz t).1,List.length_append,List.length_tail]
    have := (h t).1
    omega
  · intro t ht
    rw [(transition nz t).1,List.length_append,List.length_tail]
    have := (h t).2.2 ht
    omega

private lemma reservoir {n : ℕ} (nz : ∀ j, (state n j).1 ≠ 0)
    (t k : ℕ) (hk : k ≤ (state n t).2.length) :
    k ≤ mass (state n (t+k)).2 := by
  suffices ∃ u v, (state n (t+k)).2 = u ++ v ∧
      u.length + k = (state n t).2.length ∧ k ≤ mass v by
    obtain ⟨u,v,e,_,h⟩ := this
    rw [e,plus]
    omega
  induction k with
  | zero => exact ⟨_,[],(List.append_nil _).symm,rfl,by omega⟩
  | succ k ih =>
    obtain ⟨u,v,e,l,m⟩ := ih (by omega)
    cases u with
    | nil => simp at l;omega
    | cons d u =>
      rw [← Nat.add_assoc,(transition nz (t+k)).1,e,List.cons_append,List.tail_cons,List.append_assoc]
      refine ⟨u,_,rfl,?_,?_⟩
      · simp at l;omega
      · rw [plus]
        have := (word (nz (t+k+1))).2.1
        omega

private lemma bootstrap {n : ℕ} (nz : ∀ j, (state n j).1 ≠ 0) :
    ∃ t, 37 ≤ (state n t).2.length := by
  by_cases hn : n < 343
  · have aux (k t : ℕ) (h : check k (state n t) = true) :
        ∃ i, 37 ≤ (state n i).2.length := by
      induction k generalizing t with
      | zero => simp [check] at h
      | succ k ih =>
        simp only [check,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
        rcases h with (h|h)|h
        · exact (nz t h).elim
        · exact ⟨t,h⟩
        · exact ih (t+1) (by rwa [advance])
    exact aux 100 0 (initial n (List.mem_range.mpr hn))
  have a (k : ℕ) (hk : k ≤ 37) :
      (n : ℤ)-9*k ≤ (state n k).1 ∧ k ≤ (state n k).2.length := by
    induction k with
    | zero => exact ⟨by simp [state],by omega⟩
    | succ k ih =>
      obtain ⟨b,c⟩ := ih (by omega)
      have := (transition nz k).2
      have := (grows nz).2 k (by omega)
      constructor <;> omega
  exact ⟨37,(a 37 le_rfl).2⟩

private lemma peak {n : ℕ} (nz : ∀ j, (state n j).1 ≠ 0) {t M : ℕ}
    (h : 4*M < mass (state n t).2) :
    ∃ i ≤ (state n t).2.length, M < (state n (t+i)).1.natAbs := by
  by_contra! quiet
  exact h.not_ge (blockBound (evolve nz t).2.1 quiet)

private lemma unlimited {n : ℕ} (nz : ∀ j, (state n j).1 ≠ 0) (k : ℕ) :
    ∃ t, k + 37 ≤ (state n t).2.length := by
  induction k with
  | zero => exact bootstrap nz
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    have mass37 := reservoir nz t 37 (by omega)
    obtain ⟨i,_,big⟩ := peak nz (M:=9) (t:=t+37) mass37
    have le : (state n t).2.length ≤ (state n (t+36+i)).2.length :=
      (grows nz).1 (show t ≤ t+36+i by omega)
    rw [show t+37+i = t+36+i+1 by omega] at big
    have inc := (grows nz).2 (t+36+i) big
    exact ⟨t+36+i+1,by omega⟩

private theorem escape : OMA.R_oeis_a208059_R1.H1 := by
  intro n nz M
  obtain ⟨t,ht⟩ := unlimited nz (4*M+1)
  refine ⟨t+(4*M+1),?_⟩
  intro u hu
  have le : (state n t).2.length ≤ (state n (u-(4*M+1))).2.length :=
    (grows nz).1 (show t ≤ u-(4*M+1) by omega)
  have a := reservoir nz (u-(4*M+1)) (4*M+1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at a
  exact ⟨lt_of_lt_of_le (by omega : M < (state n t).2.length)
    ((grows nz).1 (show t ≤ u by omega)),peak nz a⟩

end SignedTrail

theorem OMA.solution : OMA.R_oeis_a208059_R1.H1 := SignedTrail.escape
