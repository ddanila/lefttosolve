import OMAStatements.S_oeis_a080070

/-! Reflection in the orbit of the product of two involutions.
The two-root traversal uses the observation of @ksepehr on the A080070 desk. -/
namespace TreeOrbit
open OMA.S_oeis_a080070 BT

def turn (x : BT) := x.mirror.refl

@[simp] theorem mm (x : BT) : x.mirror.mirror = x := by
  induction x <;> simp_all [mirror]

@[simp] theorem empty (a : BT) : a.fappend leaf = a := by
  induction a <;> simp_all [fappend]

theorem assoc (a b c : BT) : (a.fappend b).fappend c = a.fappend (b.fappend c) := by
  induction a <;> simp_all [fappend]

theorem rev (a b : BT) : (a.fappend b).refl = b.refl.fappend a.refl := by
  induction a <;> simp_all [BT.refl, fappend, assoc]

@[simp] theorem rr (x : BT) : x.refl.refl = x := by
  induction x with
  | leaf => rfl
  | node l r hl hr =>
    rw [BT.refl, rev, BT.refl, hl, hr]
    rfl

theorem first (n : ℕ) : turn (seqT (n+1)) = node (seqT n) leaf := by
  rw [turn, seqT, mm, BT.refl, rr]
  rfl

theorem pair (i j : ℕ) : turn^[i+2] (seqT (j+i+2)) =
    node (seqT j) (node (seqT i).refl leaf) := by
  induction i generalizing j with
  | zero =>
    rw [Function.iterate_succ_apply, first, Function.iterate_one]
    change (turn (seqT (j+1))).fappend (node leaf leaf) = _
    rw [first]
    rfl
  | succ i ih =>
    rw [show j+(i+1)+2 = (j+1)+i+2 by omega, Function.iterate_succ_apply', ih]
    change (turn (seqT (j+1))).fappend (node (node leaf (mirror (seqT i).refl)).refl leaf) = _
    rw [first]
    rfl

theorem reflection (n : ℕ) : turn^[n+2] (seqT n) = (seqT n).refl := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Function.iterate_succ_apply']
    suffices h : turn^[n+2] (seqT (n+1)) = (seqT (n+1)).mirror by rw [h, turn, mm]
    cases n with
    | zero => rfl
    | succ i =>
      have h := pair i 0
      rw [Nat.zero_add] at h
      rw [Function.iterate_succ_apply', h]
      rw [seqT, seqT, mm]
      rfl

theorem noEarly (n k : ℕ) (hk : 0 < k) (hn : k < n) :
    turn^[k] (seqT n) ≠ seqT n := by
  cases n with
  | zero => omega
  | succ m =>
    cases k with
    | zero => omega
    | succ i =>
      have h := pair i (m-(i+1))
      rw [show m-(i+1)+i+2 = m+1 by omega] at h
      intro e
      have t := congrArg turn e
      rw [← Function.iterate_succ_apply' turn, h, first] at t
      simp at t

theorem finiteCollision {α : Type} [Finite α] (q : BT → α) (g : α → α)
    (hq : Function.Semiconj q turn g) (bound : ℕ) :
    ∃ n > bound, q (seqT n).refl = q (seqT n) := by
  let f : Set.range q → Set.range q := fun a => ⟨g a.val, by
    obtain ⟨x,hx⟩ := a.property
    exact ⟨turn x, by rw [hq x,hx]⟩⟩
  have hs : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    refine ⟨⟨q x.refl.mirror, x.refl.mirror, rfl⟩, Subtype.ext ?_⟩
    change g (q x.refl.mirror) = q x
    rw [← hq x.refl.mirror]
    simp [turn]
  let p := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hs)
  let r : BT → Set.range q := fun x => ⟨q x,x,rfl⟩
  have hr : Function.Semiconj r turn p := fun x => Subtype.ext (hq x)
  have hu : bound+3 ≤ orderOf p*(bound+3) := Nat.le_mul_of_pos_left _ (orderOf_pos p)
  let n := orderOf p*(bound+3)-2
  refine ⟨n, by unfold n; omega, ?_⟩
  have e := hr.iterate_right (n+2) (seqT n)
  rw [reflection, ← Equiv.Perm.coe_pow, show n+2 = orderOf p*(bound+3) by unfold n; omega,
    pow_mul, pow_orderOf_eq_one, one_pow] at e
  exact congrArg Subtype.val e

theorem decode (x y : BT) (u v : List Bool)
    (h : x.word ++ false::u = y.word ++ false::v) : x = y ∧ u = v := by
  induction x generalizing y u v with
  | leaf => cases y <;> simp_all [word]
  | node l r hl hr =>
    cases y with
    | leaf => simp [word] at h
    | node a b =>
      simp only [word, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl,hrest⟩ := hl a _ _ h
      obtain ⟨rfl,rfl⟩ := hr b _ _ hrest
      exact ⟨rfl,rfl⟩

theorem words (x y : BT) : (x.fappend y).word = x.word ++ y.word := by
  induction x <;> simp_all [word, fappend]

theorem reverseWord (x : BT) : x.refl.word = (x.word.map not).reverse := by
  induction x <;> simp_all [BT.refl, word, words]

theorem criterion (n : ℕ) (hn : 3 ≤ n) :
    ((seqT n).word.map not).reverse = (seqT n).word ↔
    IsLeast {k : ℕ | 0 < k ∧ turn^[k] (seqT n) = seqT n} (n+2) := by
  rw [← reverseWord]
  constructor
  · intro h
    have e := (reflection n).trans (decode (seqT n).refl (seqT n) [] [] (by rw [h])).1
    refine ⟨⟨by omega,e⟩, ?_⟩
    rintro k ⟨hk,he⟩
    by_contra hb
    have ha : n ≤ k := le_of_not_gt fun lt => noEarly n k hk lt he
    rw [show n+2 = (n+2-k)+k by omega, Function.iterate_add_apply, he] at e
    exact noEarly n (n+2-k) (by omega) (by omega) e
  · intro h
    exact congrArg word ((reflection n).symm.trans h.1.2)

#print axioms criterion
#print axioms finiteCollision
end TreeOrbit
