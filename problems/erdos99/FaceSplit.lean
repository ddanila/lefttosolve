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

#print axioms insert_edge_face_count
#print axioms split_face_count
#print axioms split_face_list

end Erdos99Local
