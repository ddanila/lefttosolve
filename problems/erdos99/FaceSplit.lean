import Mathlib

namespace Erdos99Local

open Equiv

/-- Exchanging the incoming successors at two marked darts of one
cyclic list splits it into the two lists beginning at those darts. -/
theorem split_face_list {D : Type*} [DecidableEq D] (a b : D) (left right : List D)
    (distinct : ((a :: left) ++ (b :: right)).Nodup) :
    swap a b * (((a :: left) ++ (b :: right)).formPerm) =
      (a :: left).formPerm * (b :: right).formPerm := by
  induction left generalizing a with
  | nil =>
    simp [List.formPerm_cons_cons, ← mul_assoc, swap_mul_self]
  | cons x xs ih =>
    have hax : a ≠ x := fun h =>
      (List.nodup_cons.mp distinct).1 (by simp [h])
    have hab : a ≠ b := fun h =>
      (List.nodup_cons.mp distinct).1 (by simp [h])
    have hxb : x ≠ b := fun h =>
      (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 (by simp [h])
    have commute : swap a b * swap a x = swap a x * swap x b := by
      ext q
      simp only [Perm.mul_apply]
      by_cases hqa : q = a
      · subst q
        simp [swap_apply_def, hax, hab, hxb, Ne.symm hax]
      by_cases hqx : q = x
      · subst q
        simp [swap_apply_def, Ne.symm hab, Ne.symm hxb]
      by_cases hqb : q = b
      · subst q
        simp [swap_apply_def, Ne.symm hab, Ne.symm hxb]
      simp [swap_apply_def, hqa, hqx, hqb]
    simp only [List.cons_append, List.formPerm_cons_cons, ← mul_assoc]
    have h := ih x (List.nodup_cons.mp distinct).2
    simp only [List.cons_append] at h
    rw [commute, mul_assoc, h, ← mul_assoc]

/-- The split increases the number of cycles by one when both pieces
have at least two darts. Other disjoint cycles may be present. -/
theorem split_face_count {D : Type*} [Fintype D] [DecidableEq D]
    (a b : D) (left right : List D) (rest : Perm D)
    (distinct : ((a :: left) ++ (b :: right)).Nodup)
    (other : ∀ x ∈ (a :: left) ++ (b :: right), rest x = x)
    (hl : left ≠ []) (hr : right ≠ []) :
    (swap a b * ((((a :: left) ++ (b :: right)).formPerm) * rest)).cycleType.card =
      ((((a :: left) ++ (b :: right)).formPerm) * rest).cycleType.card + 1 := by
  let L := a :: left
  let R := b :: right
  have toRest (l : List D) (incl : ∀ x ∈ l, x ∈ L ++ R) :
      Perm.Disjoint l.formPerm rest :=
    Perm.disjoint_iff_eq_or_eq.mpr fun x =>
      if hx : x ∈ l then Or.inr (other x (incl x hx))
      else Or.inl (List.formPerm_apply_of_notMem hx)
  have both : Perm.Disjoint L.formPerm R.formPerm :=
    Perm.disjoint_iff_eq_or_eq.mpr fun x =>
      if hx : x ∈ L then
        Or.inr (List.formPerm_apply_of_notMem (distinct.disjoint hx))
      else Or.inl (List.formPerm_apply_of_notMem hx)
  have allRest := toRest (L ++ R) (fun _ hx => hx)
  have leftRest := toRest L (fun _ hx => List.mem_append_left _ hx)
  have rightRest := toRest R (fun _ hx => List.mem_append_right _ hx)
  have split := split_face_list a b left right distinct
  change swap a b * (L ++ R).formPerm = L.formPerm * R.formPerm at split
  have cycleL := List.isCycle_formPerm distinct.of_append_left
    (by have h := List.length_pos_iff.mpr hl; simp; omega)
  have cycleR := List.isCycle_formPerm distinct.of_append_right
    (by have h := List.length_pos_iff.mpr hr; simp; omega)
  have cycleAll : (L ++ R).formPerm.IsCycle := List.isCycle_formPerm distinct (by simp [L, R]; omega)
  change (swap a b * ((L ++ R).formPerm * rest)).cycleType.card =
    ((L ++ R).formPerm * rest).cycleType.card + 1
  rw [← mul_assoc, split, (leftRest.mul_left rightRest).cycleType_mul,
    both.cycleType_mul, allRest.cycleType_mul, cycleL.cycleType,
    cycleR.cycleType, cycleAll.cycleType]
  simp

/-- Cutting one face at two positions and inserting the two new darts
gives two cycles. Each old piece may have just one dart: its new dart
still makes the resulting face cycle nontrivial. -/
theorem insert_edge_face_count {D : Type*} [Fintype D] [DecidableEq D]
    (a b u v : D) (left right : List D) (rest : Perm D)
    (fresh : ((u :: a :: left) ++ (v :: b :: right)).Nodup)
    (other : ∀ x ∈ (u :: a :: left) ++ (v :: b :: right), rest x = x) :
    (swap u a * swap v b * swap a b *
      (((a :: left) ++ (b :: right)).formPerm * rest)).cycleType.card =
      (((a :: left) ++ (b :: right)).formPerm * rest).cycleType.card + 1 := by
  let L := a :: left
  let R := b :: right
  have subL : List.Sublist L (u :: L) := List.sublist_cons_self _ _
  have subR : List.Sublist R (v :: R) := List.sublist_cons_self _ _
  have subBoth : List.Sublist (L ++ R) ((u :: L) ++ (v :: R)) := subL.append subR
  have old := fresh.sublist subBoth
  have changeL : (swap v b).Disjoint L.formPerm := by
    refine Perm.disjoint_iff_eq_or_eq.mpr fun x => ?_
    by_cases hx : x ∈ L
    · have hnot := fresh.disjoint (List.mem_cons_of_mem u hx)
      exact Or.inl (swap_apply_of_ne_of_ne
        (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h])))
    · exact Or.inr (List.formPerm_apply_of_notMem hx)
  have update :
      swap u a * swap v b * swap a b * (L ++ R).formPerm =
        (u :: L).formPerm * (v :: R).formPerm := by
    rw [mul_assoc (swap u a * swap v b), split_face_list a b left right old]
    change swap u a * swap v b * (L.formPerm * R.formPerm) = _
    calc
      _ = swap u a * ((swap v b * L.formPerm) * R.formPerm) := by simp [mul_assoc]
      _ = swap u a * ((L.formPerm * swap v b) * R.formPerm) := by
        rw [changeL.commute.eq]
      _ = _ := by simp only [L, R, List.formPerm_cons_cons, mul_assoc]
  have supportRest (l : List D) (incl : ∀ x ∈ l, x ∈ (u :: L) ++ (v :: R)) :
      l.formPerm.Disjoint rest :=
    Perm.disjoint_iff_eq_or_eq.mpr fun x =>
      if hx : x ∈ l then Or.inr (other x (incl x hx))
      else Or.inl (List.formPerm_apply_of_notMem hx)
  have oldRest := supportRest (L ++ R) (fun _ hx => subBoth.subset hx)
  have leftRest := supportRest (u :: L) (fun _ hx => List.mem_append_left _ hx)
  have rightRest := supportRest (v :: R) (fun _ hx => List.mem_append_right _ hx)
  have newDisjoint : (u :: L).formPerm.Disjoint (v :: R).formPerm :=
    Perm.disjoint_iff_eq_or_eq.mpr fun x =>
      if hx : x ∈ u :: L then Or.inr (List.formPerm_apply_of_notMem (fresh.disjoint hx))
      else Or.inl (List.formPerm_apply_of_notMem hx)
  have cycleL := List.isCycle_formPerm fresh.of_append_left (by simp)
  have cycleR := List.isCycle_formPerm fresh.of_append_right (by simp)
  have cycleOld : (L ++ R).formPerm.IsCycle := List.isCycle_formPerm old (by simp [L, R]; omega)
  change (swap u a * swap v b * swap a b * ((L ++ R).formPerm * rest)).cycleType.card =
    ((L ++ R).formPerm * rest).cycleType.card + 1
  rw [← mul_assoc, update, (leftRest.mul_left rightRest).cycleType_mul,
    newDisjoint.cycleType_mul, oldRest.cycleType_mul, cycleL.cycleType,
    cycleR.cycleType, cycleOld.cycleType]
  simp

/-- The non-leaf update replaces the two links into the marked
darts by links across the new edge in opposite orientations. -/
theorem insert_edge_links {D : Type*} [DecidableEq D]
    (old : Perm D) {u v a b : D} (huv : u ≠ v) (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hu : old u = u) (hv : old v = v) :
    let updated := swap u a * swap v b * swap a b * old
    updated (old.symm a) = v ∧ updated (old.symm b) = u ∧
      updated u = a ∧ updated v = b ∧
      ∀ x, x ≠ old.symm a → x ≠ old.symm b → x ≠ u → x ≠ v →
        updated x = old x := by
  dsimp only
  simp only [Perm.mul_apply, Equiv.apply_symm_apply, hu, hv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [swap_apply_of_ne_of_ne huv.symm hva]
  · simp [swap_apply_of_ne_of_ne hva.symm hab]
  · simp [swap_apply_of_ne_of_ne hua hub, swap_apply_of_ne_of_ne huv hub]
  · simp [swap_apply_of_ne_of_ne hva hvb, swap_apply_of_ne_of_ne hub.symm hab.symm]
  · intro x hxa hxb hxu hxv
    have hu' : old x ≠ u := fun h => hxu (old.injective (h.trans hu.symm))
    have hv' : old x ≠ v := fun h => hxv (old.injective (h.trans hv.symm))
    have ha' : old x ≠ a := fun h => hxa (old.eq_symm_apply.mpr h)
    have hb' : old x ≠ b := fun h => hxb (old.eq_symm_apply.mpr h)
    rw [swap_apply_of_ne_of_ne ha' hb', swap_apply_of_ne_of_ne hv' hb',
      swap_apply_of_ne_of_ne hu' ha']

#print axioms insert_edge_links

/-- The two darts of a new leaf splice into a single face walk. On
old darts, only the predecessor of the splice point changes. -/
theorem insert_leaf_links {D : Type*} [DecidableEq D]
    (old : Perm D) {u v a : D} (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a)
    (hu : old u = u) (hv : old v = v) :
    let updated := swap u v * swap v a * old
    updated (old.symm a) = u ∧ updated u = v ∧ updated v = a ∧
      ∀ x, x ≠ old.symm a → x ≠ u → x ≠ v → updated x = old x := by
  dsimp only
  simp only [Perm.mul_apply, Equiv.apply_symm_apply, hu, hv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp [swap_apply_of_ne_of_ne huv hua]
  · simp [swap_apply_of_ne_of_ne hua.symm hva.symm]
  · intro x hxa hxu hxv
    have hu' : old x ≠ u := fun h => hxu (old.injective (h.trans hu.symm))
    have hv' : old x ≠ v := fun h => hxv (old.injective (h.trans hv.symm))
    have ha' : old x ≠ a := fun h => hxa (old.eq_symm_apply.mpr h)
    rw [swap_apply_of_ne_of_ne hv' ha', swap_apply_of_ne_of_ne hu' hv']

/-- Splicing a leaf into an existing nontrivial face cycle preserves
the number of face cycles. Other cycles are disjoint from the splice. -/
theorem insert_leaf_face_count {D : Type*} [Fintype D] [DecidableEq D]
    (u v a : D) (tail : List D) (rest : Perm D) (htail : tail ≠ [])
    (fresh : (u :: v :: a :: tail).Nodup)
    (other : ∀ x ∈ u :: v :: a :: tail, rest x = x) :
    (swap u v * swap v a * ((a :: tail).formPerm * rest)).cycleType.card =
      ((a :: tail).formPerm * rest).cycleType.card := by
  have old := (List.nodup_cons.mp (List.nodup_cons.mp fresh).2).2
  have disjoint {l : List D} (incl : ∀ x ∈ l, x ∈ u :: v :: a :: tail) :
      l.formPerm.Disjoint rest :=
    Perm.disjoint_iff_eq_or_eq.mpr fun x =>
      if hx : x ∈ l then Or.inr (other x (incl x hx))
      else Or.inl (List.formPerm_apply_of_notMem hx)
  have oldRest := disjoint (l := a :: tail) (fun _ hx =>
    List.mem_cons_of_mem u (List.mem_cons_of_mem v hx))
  have newRest := disjoint (l := u :: v :: a :: tail) (fun _ hx => hx)
  have cycleOld := List.isCycle_formPerm old
    (by have hp := List.length_pos_iff.mpr htail; simp; omega)
  have cycleNew := List.isCycle_formPerm fresh (by simp)
  have update : swap u v * swap v a * (a :: tail).formPerm =
      (u :: v :: a :: tail).formPerm := by
    simp only [List.formPerm_cons_cons, mul_assoc]
  rw [← mul_assoc, update, newRest.cycleType_mul, oldRest.cycleType_mul,
    cycleNew.cycleType, cycleOld.cycleType]
  simp

#print axioms insert_leaf_links
#print axioms insert_leaf_face_count
#print axioms insert_edge_face_count
#print axioms split_face_count
#print axioms split_face_list

end Erdos99Local
