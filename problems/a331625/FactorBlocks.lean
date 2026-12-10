import Mathlib

namespace A331625

private theorem countP_rank (p : ℕ → Bool)
    (hmono : ∀ a b, a ≤ b → p a = true → p b = true)
    (w : List ℕ) (hs : w.Pairwise (· ≥ ·)) (i : ℕ) (hi : i < w.length) :
    p w[i] = true ↔ i < w.countP p := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    by_cases ha : p a = true
    · cases i with
      | zero => simp [ha]
      | succ i =>
        have hi' : i < w.length := by simpa using hi
        simpa [List.countP_cons, ha, Nat.succ_eq_add_one] using ih htail i hi'
    · have hfalse : ∀ b ∈ w, p b = false := by
        intro b hb
        cases h : p b
        · rfl
        · exact False.elim (ha (hmono b a (hhead b hb) h))
      have hc : w.countP p = 0 := List.countP_eq_zero.mpr (fun b hb => by simp [hfalse b hb])
      have hh : p a = false := Bool.eq_false_of_not_eq_true ha
      have hd : p (a :: w)[i] = false := by
        have hm := List.getElem_mem (l := a :: w) hi
        rcases List.mem_cons.mp hm with hm | hm
        · rw [hm, hh]
        · exact hfalse _ hm
      simp [hc, hh, hd]

private theorem countP_le_eq (w : List ℕ) (q : ℕ) :
    w.countP (fun n => decide (q ≤ n)) =
      w.countP (fun n => decide (q < n)) + w.count q := by
  induction w with
  | nil => simp
  | cons n w ih =>
    rcases lt_trichotomy q n with h | rfl | h
    · simp [ih, h, h.le, h.ne.symm]
      omega
    · simp [ih]
      omega
    · simp [ih, not_le.mpr h, not_lt.mpr h.le, h.ne]

/-- Every index inside the block of copies of q has value q. -/
theorem get_eq_of_between_counts (w : List ℕ) (q i : ℕ) (hi : i < w.length)
    (hs : w.Pairwise (· ≥ ·))
    (hlo : w.countP (fun n => decide (q < n)) ≤ i)
    (hhi : i < w.countP (fun n => decide (q < n)) + w.count q) :
    w[i] = q := by
  have hle := (countP_rank (fun n => decide (q ≤ n))
    (fun a b hab ha => decide_eq_true ((of_decide_eq_true ha).trans hab)) w hs i hi).mpr
    (by rwa [countP_le_eq])
  have hlt := (countP_rank (fun n => decide (q < n))
    (fun a b hab ha => decide_eq_true ((of_decide_eq_true ha).trans_le hab)) w hs i hi).mp
  have hq : q ≤ w[i] := of_decide_eq_true hle
  by_contra hn
  exact (not_lt_of_ge hlo) (hlt (decide_eq_true (lt_of_le_of_ne hq (Ne.symm hn))))

/-- The first and last copies of q give the desired pair if their indexed
prime bases satisfy the separation inequality. -/
theorem separated_pair_of_count (n q m : ℕ) (hm : 2 ≤ m)
    (hcopies : m ≤ n.primeFactorsList.count q)
    (hsep :
      let r := n.primeFactorsList.countP (fun p => decide (q < p))
      Nat.nth Nat.Prime r ^ q < Nat.nth Nat.Prime (r + m - 1)) :
    let w := n.primeFactorsList.reverse
    ∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j ∧
      Nat.nth Nat.Prime i ^ w.get i < Nat.nth Nat.Prime j := by
  let w := n.primeFactorsList.reverse
  let r := w.countP (fun p => decide (q < p))
  have hr : r = n.primeFactorsList.countP (fun p => decide (q < p)) := by
    simp [r, w]
  have hwcopies : m ≤ w.count q := by simpa [w] using hcopies
  have hs : w.Pairwise (· ≥ ·) :=
    List.pairwise_reverse.mpr (Nat.primeFactorsList_sorted n).pairwise
  have hlen : r + m ≤ w.length := by
    have hc := List.countP_le_length (l := w) (p := fun p => decide (q ≤ p))
    rw [countP_le_eq] at hc
    exact (Nat.add_le_add_left hwcopies r).trans hc
  let i : Fin w.length := ⟨r, by omega⟩
  let j : Fin w.length := ⟨r + m - 1, by omega⟩
  have hi : w.get i = q :=
    get_eq_of_between_counts w q r i.isLt hs le_rfl (by change r < r + w.count q; omega)
  have hj : w.get j = q :=
    get_eq_of_between_counts w q (r + m - 1) j.isLt hs
      (by change r ≤ r + m - 1; omega) (by change r + m - 1 < r + w.count q; omega)
  refine ⟨i, j, ?_, hi.trans hj.symm, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    change r = r + m - 1 at hv
    omega
  · rw [hi]
    change Nat.nth Nat.Prime r ^ q < Nat.nth Nat.Prime (r + m - 1)
    rw [hr]
    exact hsep

end A331625
