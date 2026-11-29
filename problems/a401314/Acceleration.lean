import OMAStatements.S_oeis_a401314
import Mathlib

open Function OMA.S_oeis_a401314

namespace A401314

/-- One original step on zero or a state congruent to 2 mod 4,
and two original steps otherwise. -/
def jump (y : ℕ) : ℕ :=
  if y = 0 then 2
  else if y % 2 = 1 then (3 * y + 1) / 2
  else if y % 4 = 0 then 3 * (y / 4)
  else (y - 2) / 4

private theorem jump_one {y : ℕ} (hy : y = 0 ∨ y % 4 = 2) : jump y = step y := by
  rcases hy with rfl | hy
  · decide
  · have he : ¬ y % 2 = 1 := by omega
    have hz : y ≠ 0 := by omega
    have hf : ¬ y % 4 = 0 := by omega
    simp [jump, step, hz, he, hf]

private theorem jump_two {y : ℕ} (hy : ¬ (y = 0 ∨ y % 4 = 2)) :
    jump y = step (step y) ∧ step y ≠ 2 := by
  have hz : y ≠ 0 := fun hz => hy (Or.inl hz)
  by_cases ho : y % 2 = 1
  · have he : (6 * y + 4) % 2 ≠ 1 := by omega
    have hf : (6 * y + 4) % 4 ≠ 0 := by omega
    simp only [jump, step, if_neg hz, if_pos ho, if_neg he, if_neg hf]
    omega
  · have hf : y % 4 = 0 := by
      have hn : y % 4 ≠ 2 := fun h => hy (Or.inr h)
      omega
    have he : (3 * y + 2) % 2 ≠ 1 := by omega
    have hf' : (3 * y + 2) % 4 ≠ 0 := by omega
    simp only [jump, step, if_neg hz, if_neg ho, if_pos hf, if_neg he, if_neg hf']
    omega

private theorem slow_of_fast (k y : ℕ) (hk : jump^[k] y = 2) :
    ∃ j, step^[j] y = 2 := by
  induction k generalizing y with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    obtain ⟨j, hj⟩ := ih (jump y) hk
    by_cases hy : y = 0 ∨ y % 4 = 2
    · rw [jump_one hy] at hj
      exact ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩
    · rw [(jump_two hy).1] at hj
      exact ⟨j + 1 + 1, by rwa [Function.iterate_succ_apply, Function.iterate_succ_apply]⟩

private theorem fast_of_slow (k y : ℕ) (hk : step^[k] y = 2) :
    ∃ j, jump^[j] y = 2 := by
  induction k using Nat.strong_induction_on generalizing y with
  | h k ih =>
    cases k with
    | zero => exact ⟨0, hk⟩
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      by_cases hy : y = 0 ∨ y % 4 = 2
      · rw [← jump_one hy] at hk
        obtain ⟨j, hj⟩ := ih k (by omega) _ hk
        exact ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩
      · cases k with
        | zero => exact False.elim ((jump_two hy).2 hk)
        | succ k =>
          rw [Function.iterate_succ_apply, ← (jump_two hy).1] at hk
          obtain ⟨j, hj⟩ := ih k (by omega) _ hk
          exact ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩

/-- The acceleration preserves reachability of the exact target state. -/
theorem reaches_target_iff (y : ℕ) :
    (∃ k, step^[k] y = 2) ↔ ∃ k, jump^[k] y = 2 := by
  exact ⟨fun ⟨k, hk⟩ => fast_of_slow k y hk, fun ⟨k, hk⟩ => slow_of_fast k y hk⟩

/-- Reformulation of the exact merged platform statement. -/
theorem target_iff_accelerated :
    (type_of% @OMA.S_oeis_a401314.main) ↔ ∀ n : ℕ, ∃ k, jump^[k] (2 * n) = 2 := by
  exact forall_congr' fun n => reaches_target_iff (2 * n)

private theorem reaches_of_jump {y : ℕ} (h : ∃ k, jump^[k] (jump y) = 2) :
    ∃ k, jump^[k] y = 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

/-- Even states and odd states congruent to one modulo eight can be
eliminated from the unbounded convergence problem by descent. -/
theorem target_iff_remaining_odd_states :
    (type_of% @OMA.S_oeis_a401314.main) ↔
      ∀ y : ℕ, y % 2 = 1 → y % 8 ≠ 1 → ∃ k, jump^[k] y = 2 := by
  rw [target_iff_accelerated]
  constructor
  · intro h y ho _
    obtain ⟨k, hk⟩ := h (2 * y + 1)
    cases k with
    | zero => change 2 * (2 * y + 1) = 2 at hk; omega
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      have he : jump (2 * (2 * y + 1)) = y := by
        unfold jump
        split <;> try omega
        split <;> try omega
        split <;> omega
      rw [he] at hk
      exact ⟨k, hk⟩
  · intro h
    have hall (y : ℕ) : ∃ k, jump^[k] y = 2 := by
      induction y using Nat.strong_induction_on with
      | h y ih =>
        by_cases hz : y = 0
        · subst y
          exact ⟨1, by decide⟩
        · by_cases ho : y % 2 = 1
          · by_cases hr : y % 8 = 1
            · apply reaches_of_jump
              apply reaches_of_jump
              apply ih
              have hj : jump y = (3 * y + 1) / 2 := by simp [jump, hz, ho]
              have hs : ((3 * y + 1) / 2) % 4 = 2 := by omega
              have hj' : jump ((3 * y + 1) / 2) = (((3 * y + 1) / 2) - 2) / 4 := by
                have hz' : (3 * y + 1) / 2 ≠ 0 := by omega
                have hp' : ((3 * y + 1) / 2) % 2 ≠ 1 := by omega
                have hm' : ((3 * y + 1) / 2) % 4 ≠ 0 := by omega
                simp [jump, hz', hp', hm']
              rw [hj, hj']
              omega
            · exact h y ho hr
          · apply reaches_of_jump
            apply ih
            simp only [jump, if_neg hz, if_neg ho]
            split <;> omega
    exact fun n => hall (2 * n)

end A401314
