/-
Copyright 2025 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Erdos373.S comes from FormalConjectures/ErdosProblems/373.lean at
eba4bb653e77d345ced35adab1a25d20ca460701. The explicit membership type
is from Rahil Banthia's Challenge.lean at 0c18f3fc71e73e2b027c76bc0ba819a902fa8b38.
-/
import OMAStatements.S_oeis_a075082_c2

/-!
Derive the corrected conjecture from the exponent-one theorem.
The argument takes the theorem as input and never uses the imported placeholder.
-/

namespace A075082
open scoped Nat
open OMA.S_oeis_a075082_c2

namespace Erdos373

/-- All solutions with indices in [2,n−2], in decreasing order with ties allowed. -/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

end Erdos373
open Erdos373

def Classification : Prop :=
  ∀ (n : ℕ) (l : List ℕ),
    (n, l) ∈ S ↔
      (n = 9 ∧ l = [7, 3, 3, 2]) ∨
      (n = 10 ∧ l = [7, 6]) ∨
      (n = 10 ∧ l = [7, 5, 3]) ∨
      (n = 16 ∧ l = [14, 5, 2])

/-- The gap condition on the head follows from an entrywise condition after sorting.
    Multiplicities are still allowed at this point. -/
theorem gap (hc : Classification) (n : ℕ) (hn : 2 ≤ n) (s : Multiset ℕ)
    (bound : ∀ a ∈ s, 2 ≤ a ∧ a < n - 1)
    (prod : n ! = (s.map Nat.factorial).prod) :
    (n = 9 ∧ s = ↑[7, 3, 3, 2]) ∨ (n = 10 ∧ s = ↑[7, 6]) ∨
    (n = 10 ∧ s = ↑[7, 5, 3]) ∨ (n = 16 ∧ s = ↑[14, 5, 2]) := by
  let l := s.sort (· ≥ ·)
  have he : (↑l : Multiset ℕ) = s := Multiset.sort_eq _ _
  have hb (a) (ha : a ∈ l) : 2 ≤ a ∧ a < n - 1 :=
    bound a (by rw [← he]; exact Multiset.mem_coe.mpr ha)
  have hh : l.headI < n - 1 := by
    cases e : l with
    | nil => change 0 < n - 1; omega
    | cons a t => exact (hb a (by rw [e]; exact List.mem_cons_self)).2
  have hp : n ! = (l.map Nat.factorial).prod := by
    rw [← he] at prod
    simpa using prod
  have hm : (n, l) ∈ S :=
    ⟨hp, Multiset.pairwise_sort _ _, hh, fun a ha => (hb a ha).1⟩
  rw [← he]
  rcases (hc n l).mp hm with h | h | h | h
  · exact .inl ⟨h.1, congrArg _ h.2⟩
  · exact .inr (.inl ⟨h.1, congrArg _ h.2⟩)
  · exact .inr (.inr (.inl ⟨h.1, congrArg _ h.2⟩))
  · exact .inr (.inr (.inr ⟨h.1, congrArg _ h.2⟩))


/-- The nonunit indices in A058295 are distinct. -/
def Distinct (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ a ∈ s, 2 ≤ a) ∧ n = ∏ a ∈ s, Nat.factorial a

theorem collapse (n : ℕ) (hn : 2 ≤ n) (s : Finset ℕ)
    (bound : ∀ a ∈ s, 2 ≤ a) (prod : n ! = ∏ a ∈ s, Nat.factorial a)
    (ht : n - 1 ∈ s) : Distinct n := by
  refine ⟨s.erase (n - 1), fun k hk => bound k (Finset.mem_of_mem_erase hk), ?_⟩
  apply Nat.mul_right_cancel (Nat.factorial_pos (n - 1))
  rw [Finset.prod_erase_mul _ _ ht, ← prod]
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
    (Nat.factorial_succ (n - 1)).symm

theorem distinct_bound {n a : ℕ} (hn : 0 < n) (h2 : n ≠ 2) (ha : 2 ≤ a)
    (hd : a ! ∣ n) : a < n - 1 := by
  rcases Nat.eq_or_lt_of_le ha with he | h
  · subst a
    change 2 ∣ n at hd
    omega
  · have m := Nat.mul_le_mul_left a (Nat.self_le_factorial (a - 1))
    have l := Nat.le_of_dvd hn hd
    have e : a ! = a * (a - 1) ! := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ a by omega)] using
        Nat.factorial_succ (a - 1)
    have k := Nat.mul_le_mul_left a (show 2 ≤ a - 1 by omega)
    rw [e] at l
    omega

theorem expand {n : ℕ} (hn : 0 < n) (h2 : n ≠ 2) (h : Distinct n) : InA075082 n := by
  rcases h with ⟨s, hs, hp⟩
  by_cases h1 : n = 1
  · exact ⟨∅, by simp, by simp [h1]⟩
  have b (a) (ha : a ∈ s) : a < n - 1 :=
    distinct_bound hn h2 (hs a ha) (hp.symm ▸ Finset.dvd_prod_of_mem Nat.factorial ha)
  have no : n - 1 ∉ s := fun ha => (lt_irrefl _ (b _ ha))
  refine ⟨insert (n - 1) s, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with h | h
    · omega
    · have := b a h
      have := hs a h
      omega
  · rw [Finset.prod_insert no, ← hp, mul_comm]
    simpa only [Nat.sub_add_cancel hn] using Nat.factorial_succ (n - 1)

theorem no_two : ¬ InA075082 2 := by
  rintro ⟨s, b, hp⟩
  have h : (∏ a ∈ s, Nat.factorial a) = 1 := by
    refine Finset.prod_eq_one fun a ha => ?_
    have := b a ha
    rw [show a = 1 by omega]
    rfl
  rw [h] at hp
  exact absurd hp (by decide)

theorem exceptions {n : ℕ} (h : n = 10 ∨ n = 16) : InA075082 n ∧ ¬ Distinct n := by
  constructor
  · rcases h with rfl | rfl
    · exact ⟨{6, 7}, by simp, by decide⟩
    · exact ⟨{2, 5, 14}, by simp, by decide⟩
  · rintro ⟨s, b, hp⟩
    have sub : s ⊆ {2} := by
      intro a ha
      have := b a ha
      by_contra he
      simp only [Finset.mem_singleton] at he
      have hd : 3 ∣ n := by
        rw [hp]
        exact dvd_trans (Nat.dvd_factorial (by decide) (by omega))
          (Finset.dvd_prod_of_mem Nat.factorial ha)
      omega
    rcases Finset.subset_singleton_iff.mp sub with rfl | rfl
    · simp at hp
      omega
    · simp at hp
      omega

/-- A075082 is A058295 with 2 removed and 10 and 16 added. -/
theorem characterize (hc : Classification) (n : ℕ) (hn : 0 < n) :
    InA075082 n ↔ n ≠ 2 ∧ (Distinct n ∨ n = 10 ∨ n = 16) := by
  constructor
  swap
  · rintro ⟨h2, hd | hx⟩
    · exact expand hn h2 hd
    · exact (exceptions hx).1
  intro hi
  refine ⟨fun h => no_two (h ▸ hi), ?_⟩
  obtain ⟨s, hs, hprod⟩ := hi
  by_cases h : n = 1
  · subst n
    exact .inl ⟨∅, by simp, by simp⟩
  let t := s.erase 1
  have ht (a) (ha : a ∈ t.val) : 2 ≤ a ∧ a < n := by
    obtain ⟨hne, ha'⟩ := Finset.mem_erase.mp (show a ∈ s.erase 1 from ha)
    have := hs a ha'
    omega
  have hp : n ! = (t.val.map Nat.factorial).prod := by
    change n ! = ∏ a ∈ s.erase 1, Nat.factorial a
    rw [Finset.prod_erase s (f := Nat.factorial) (by decide : (1 : ℕ) ! = 1)]
    exact hprod
  by_cases top : n - 1 ∈ t.val
  · exact .inl (collapse n (by omega) t (fun a ha => (ht a ha).1) hp top)
  have b (a) (ha : a ∈ t.val) : 2 ≤ a ∧ a < n - 1 := by
    have := ht a ha
    have ne : a ≠ n - 1 := fun e => top (e ▸ ha)
    omega
  rcases gap hc n (by omega) t.val b hp with h9 | h6 | h5 | h16
  · have hd := t.nodup
    rw [h9.2] at hd
    exact absurd hd (by decide)
  · exact .inr (.inl h6.1)
  · exact .inr (.inl h5.1)
  · exact .inr (.inr h16.1)

theorem transfer (hc : Classification) : type_of% @OMA.S_oeis_a075082_c2.main := by
  intro n hn hi h10
  rcases ((characterize hc n hn).mp hi).2 with ⟨s, b, hp⟩ | he | he
  · exact ⟨s.val, b, hp⟩
  · exact (h10 he).elim
  · rw [he]
    exact ⟨↑[2, 2, 2, 2], by simp, by decide⟩

#print axioms gap
#print axioms collapse
#print axioms distinct_bound
#print axioms expand
#print axioms no_two
#print axioms exceptions
#print axioms characterize
#print axioms transfer

end A075082
