import OMAStatements.S_oeis_a343017

namespace A343017

open OMA.S_oeis_a343017
open scoped Classical

theorem mem_subsetSums_cons {x m : ℕ} {xs : List ℕ} :
    m ∈ subsetSums (x :: xs) ↔ m ∈ subsetSums xs ∨
      ∃ t ∈ subsetSums xs, x + t = m := by
  simp [subsetSums]

theorem subsetSums_le_sum {xs : List ℕ} {m : ℕ}
    (hm : m ∈ subsetSums xs) : m ≤ xs.sum := by
  induction xs generalizing m with
  | nil => simpa [subsetSums] using hm
  | cons x xs ih =>
    rw [mem_subsetSums_cons] at hm
    rcases hm with hm | ⟨t, ht, rfl⟩
    · have := ih hm
      simp only [List.sum_cons]
      omega
    · exact Nat.add_le_add_left (ih ht) x

theorem subsetSums_reflect {xs : List ℕ} {m : ℕ}
    (hm : m ∈ subsetSums xs) : xs.sum - m ∈ subsetSums xs := by
  induction xs generalizing m with
  | nil => simp [subsetSums]
  | cons x xs ih =>
    rw [mem_subsetSums_cons] at hm ⊢
    rcases hm with hm | ⟨t, ht, rfl⟩
    · right
      refine ⟨xs.sum - m, ih hm, ?_⟩
      have := subsetSums_le_sum hm
      simp only [List.sum_cons]
      omega
    · left
      rw [show (x :: xs).sum - (x + t) = xs.sum - t by simp only [List.sum_cons]; omega]
      exact ih ht

theorem mem_subsetSums_reflect_iff {xs : List ℕ} {m : ℕ} (h : m ≤ xs.sum) :
    xs.sum - m ∈ subsetSums xs ↔ m ∈ subsetSums xs := by
  constructor
  · intro hm
    have hr := subsetSums_reflect hm
    rwa [show xs.sum - (xs.sum - m) = m by omega] at hr
  · exact subsetSums_reflect

theorem mem_subsetSums_append_singleton {xs : List ℕ} {x m : ℕ} :
    m ∈ subsetSums (xs ++ [x]) ↔
      m ∈ subsetSums xs ∨ ∃ t ∈ subsetSums xs, x + t = m := by
  induction xs generalizing m with
  | nil => simp [subsetSums, eq_comm]
  | cons y ys ih =>
    simp only [List.cons_append, mem_subsetSums_cons, ih]
    constructor
    · rintro ((hm | ⟨t, ht, rfl⟩) | ⟨u, (hu | ⟨t, ht, rfl⟩), rfl⟩)
      · exact Or.inl (Or.inl hm)
      · exact Or.inr ⟨t, Or.inl ht, rfl⟩
      · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
      · exact Or.inr ⟨y + t, Or.inr ⟨t, ht, rfl⟩, by omega⟩
    · rintro ((hm | ⟨t, ht, rfl⟩) | ⟨u, (hu | ⟨t, ht, rfl⟩), rfl⟩)
      · exact Or.inl (Or.inl hm)
      · exact Or.inr ⟨t, Or.inl ht, rfl⟩
      · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
      · exact Or.inr ⟨x + t, Or.inr ⟨t, ht, rfl⟩, by omega⟩

theorem mem_subsetSums_append_of_lt {xs : List ℕ} {x m : ℕ} (h : m < x) :
    m ∈ subsetSums (xs ++ [x]) ↔ m ∈ subsetSums xs := by
  rw [mem_subsetSums_append_singleton]
  exact ⟨fun hm => hm.elim id (by rintro ⟨t, -, ht⟩; omega), Or.inl⟩

theorem mem_middle_iff {xs : List ℕ} {x t : ℕ} (h : x + t ≤ xs.sum) :
    x + t ∈ subsetSums (xs ++ [x]) ↔
      t ∈ subsetSums xs ∨ xs.sum - (x + t) ∈ subsetSums xs := by
  rw [mem_subsetSums_append_singleton, ← mem_subsetSums_reflect_iff h]
  constructor
  · rintro (hm | ⟨u, hu, equality⟩)
    · exact Or.inr hm
    · exact Or.inl (show t ∈ subsetSums xs by rwa [show t = u by omega])
  · rintro (ht | hm)
    · exact Or.inr ⟨t, ht, rfl⟩
    · exact Or.inl hm

theorem infinite_eligible (xs : List ℕ) : (Set.ofPred (eligible xs)).Infinite := by
  refine (Set.Ioi_infinite (max xs.sum (xs.getLastD 0))).mono ?_
  intro m hm
  have hsum := lt_of_le_of_lt (le_max_left _ _) (Set.mem_Ioi.mp hm)
  have hlast := lt_of_le_of_lt (le_max_right _ _) (Set.mem_Ioi.mp hm)
  exact ⟨hlast, fun h => (not_le_of_gt hsum) (subsetSums_le_sum h)⟩

theorem initialSegment_length (n : ℕ) : (initialSegment n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initialSegment, ih]

theorem a_succ_eq_nextTerm (n : ℕ) : a (n + 1) = nextTerm (initialSegment n) := by
  simp [a, initialSegment]

theorem a_succ_eligible (n : ℕ) : eligible (initialSegment n) (a (n + 1)) := by
  rw [a_succ_eq_nextTerm, nextTerm]
  exact Nat.nth_mem_of_infinite (infinite_eligible _) _

theorem a_strictMono : StrictMono a := by
  exact strictMono_nat_of_lt_succ fun n => (a_succ_eligible n).1

theorem a_succ_count (n : ℕ) : Nat.count (eligible (initialSegment n)) (a (n + 1)) = n := by
  rw [a_succ_eq_nextTerm, nextTerm,
    Nat.count_nth_of_infinite (infinite_eligible _), initialSegment_length]

end A343017
