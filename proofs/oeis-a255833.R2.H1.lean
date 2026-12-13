import OMAReductions.R_oeis_a255833_R2
import Mathlib

/-!
OEIS A255833. Use the first prefix product in a large residue class
as a common denominator. Skipping the next index keeps every quotient
strictly above two. The prefix-product idea comes from oeis-a256557.R1.
-/

theorem OMA.solution : OMA.R_oeis_a255833_R2.H1 := by
  intro m L hm all size
  let P (i : ℕ) := (L.take i).prod
  have pos (i) : 0 < P i := List.prod_pos fun p hp =>
    lt_of_lt_of_le (by decide : 0 < 2) (all p (List.mem_of_mem_take hp)).1
  have twice (i) (hi : i < L.length) : P i * 2 ≤ P (i+1) := by
    unfold P
    rw [List.prod_take_succ L i hi]
    exact Nat.mul_le_mul_left _ (all _ (List.getElem_mem hi)).1
  have strict (i j : ℕ) (lt : i < j) (le : j ≤ L.length) : P i < P j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := twice j le
      have := pos j
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|h
      · omega
      · have := ih h (by omega); omega
  let col (i : Fin L.length) : Fin m := ⟨P i.val % m,Nat.mod_lt _ hm⟩
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨r,hr⟩ := Fintype.exists_le_card_fiber_of_mul_le_card col (n := m+4)
    (by simpa using size)
  obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq hr
  let e := s.orderEmbOfFin hcard
  have same (i) : P (e i).val % m = r.val :=
    congrArg Fin.val (Finset.mem_filter.mp (hs (s.orderEmbOfFin_mem hcard i))).2
  let a := (e 0).val
  let idx (i : Fin (m+2)) : Fin (m+4) := ⟨i.val+2,by omega⟩
  let b (i) := (e (idx i)).val
  have gap (i) : a+1 < b i := by
    have h : a < (e 1).val := e.strictMono (by simp)
    have h' : (e 1).val < b i := e.strictMono (by simp [Fin.lt_def,idx])
    omega
  let w (i) := ((L.take (b i)).drop a).prod
  have eq (i) : P a * w i = P (b i) := by
    have h := (L.take (b i)).prod_take_mul_prod_drop a
    rw [List.take_take,min_eq_left (by have := gap i; omega)] at h
    exact h
  refine ⟨w,?_,fun i => ⟨?_,?_,?_⟩⟩
  · intro i j hij
    have h : P (b i) = P (b j) := by rw [← eq,← eq,hij]
    have he : b i = b j := by
      rcases lt_trichotomy (b i) (b j) with lt|he|gt
      · exact (ne_of_lt (strict _ _ lt (e (idx j)).isLt.le) h).elim
      · exact he
      · exact (ne_of_lt (strict _ _ gt (e (idx i)).isLt.le) h.symm).elim
    have := congrArg Fin.val (e.injective (Fin.ext he : e (idx i) = e (idx j)))
    simp [idx] at this
    exact Fin.ext this
  · have hb : b i < L.length := (e (idx i)).isLt
    have g := gap i
    have h := (twice a (by omega)).trans_lt (strict _ _ (gap i) hb.le)
    rw [← eq] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := (L.take (b i)).prod_take_mul_prod_drop a
    have h2 := L.prod_take_mul_prod_drop (b i)
    exact (dvd_of_mul_left_eq _ h).trans (dvd_of_mul_right_eq _ h2)
  · have cop (l : List ℕ) (sub : l ⊆ L) : l.prod.Coprime m := by
      induction l with
      | nil => simp
      | cons p l ih =>
        rw [List.prod_cons]
        exact ((all p (sub List.mem_cons_self)).2).mul_left
          (ih fun _ h => sub (List.mem_cons_of_mem _ h))
    apply Nat.ModEq.cancel_left_of_coprime (cop (L.take a) (List.take_subset _ _)).symm
    rw [eq,mul_one]
    exact (same (idx i)).trans (same 0).symm
