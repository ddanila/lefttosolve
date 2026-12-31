/-
Copyright 2025 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Suranyi is the statement Erdos373.erdos_373.variants.suranyi in
google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/373.lean.
-/
import OMAStatements.S_oeis_a109095

namespace A109095
open scoped Nat

def Suranyi : Prop :=
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}
      = {(10, 7, 6)}

def Term (n : ℕ) : Prop :=
  ∃ a b : ℕ, 2 ≤ a ∧ a < n ∧ 2 ≤ b ∧ b < n ∧ n ! = a ! * b !

theorem ordered (hs : Suranyi) {n a b : ℕ}
    (ha : a < n) (hb : 2 ≤ b) (hba : b ≤ a) (he : n ! = a ! * b !) :
    (n, a, b) = (10, 7, 6) ∨ (a + 1 = n ∧ n = b !) := by
  by_cases e : a + 1 = n
  · subst n
    right
    refine ⟨rfl, Nat.mul_right_cancel (Nat.factorial_pos a) ?_⟩
    rw [← Nat.factorial_succ, he, mul_comm]
  left
  change {(m, x, y) : ℕ × ℕ × ℕ |
    m ! = x ! * y ! ∧ 1 < m ∧ 1 < x ∧ 1 < y ∧ y ≤ x ∧ x + 1 ≠ m} = _ at hs
  apply Set.mem_singleton_iff.mp
  rw [← hs]
  exact ⟨he, by omega, by omega, hb, hba, e⟩

theorem transfer (hs : Suranyi) : type_of% @OMA.S_oeis_a109095.main := by
  intro n a b ha han hb hbn e
  rcases le_total b a with h | h
  · rcases ordered hs han hb h e with h10 | ht
    · exact .inl (congrArg Prod.fst h10)
    · exact .inr ⟨b, ht.2⟩
  · rcases ordered hs hbn ha h (e.trans (mul_comm _ _)) with h10 | ht
    · exact .inl (congrArg Prod.fst h10)
    · exact .inr ⟨a, ht.2⟩

theorem least {n : ℕ} (h : Term n) : 6 ≤ n := by
  obtain ⟨a, b, ha, han, hb, hbn, he⟩ := h
  by_contra e
  interval_cases n <;> interval_cases a <;> interval_cases b <;> norm_num [Nat.factorial] at he

theorem trivial_family {x : ℕ} (hx : 3 ≤ x) : Term x.factorial := by
  have hn : 6 ≤ x ! := Nat.factorial_le hx
  have hp : 0 < x ! := by omega
  have hlt : x < x ! := by
    have hl := Nat.mul_le_mul_left x (Nat.self_le_factorial (x - 1))
    have hr := Nat.mul_le_mul_left x (show 2 ≤ x - 1 by omega)
    have h : x ! = x * (x - 1) ! := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ x by omega)] using Nat.factorial_succ (x - 1)
    omega
  refine ⟨x, x.factorial - 1, by omega, hlt, by omega, by omega, ?_⟩
  simpa only [Nat.sub_add_cancel hp] using Nat.factorial_succ (x.factorial - 1)

theorem terms :
    (type_of% @OMA.S_oeis_a109095.main) ↔
      ∀ n : ℕ, Term n ↔ n = 10 ∨ ∃ x : ℕ, 3 ≤ x ∧ n = x ! := by
  constructor
  · intro hm n
    constructor
    · intro h
      have l := least h
      obtain ⟨a, b, ha, han, hb, hbn, he⟩ := h
      rcases hm n a b ha han hb hbn he with ht | ⟨x, hx⟩
      · exact .inl ht
      · refine .inr ⟨x, ?_, hx⟩
        by_contra e
        have hle : x ! ≤ 2 := Nat.factorial_le (show x ≤ 2 by omega)
        omega
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨7, 6, by decide, by decide, by decide, by decide, by decide⟩
      · exact trivial_family hx
  · intro hm n a b ha han hb hbn he
    rcases (hm n).mp ⟨a, b, ha, han, hb, hbn, he⟩ with ht | ⟨x, _, hx⟩
    · exact .inl ht
    · exact .inr ⟨x, hx⟩

#print axioms ordered
#print axioms transfer
#print axioms least
#print axioms trivial_family
#print axioms terms

end A109095
