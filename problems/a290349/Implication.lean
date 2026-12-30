import Mathlib

/-!
Interface between A290349, as stated by Sudharsan Rajendiran, and the
two conclusions in Mark Vladimir Prizmic's congruent number project.
-/

namespace LeastCongruentCheck

def IsCongruent (m : ℕ) : Prop :=
  0 < m ∧ ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y / 2 = m

noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ IsCongruent (k * n)}

def triangle (n : ℕ) : Prop :=
  ∃ (a b c : ℚ), a ^ 2 + b ^ 2 = c ^ 2 ∧ n = (2⁻¹ : ℚ) * a * b

theorem signs {n : ℕ} (hn : 0 < n) : IsCongruent n ↔ triangle n := by
  constructor
  · rintro ⟨_, x, y, z, _, _, h, e⟩
    exact ⟨x, y, z, h, by rw [← e]; ring⟩
  · rintro ⟨x, y, z, h, e⟩
    have pos : 0 < (n : ℚ) := by exact_mod_cast hn
    have area : x * y / 2 = (n : ℚ) := by rw [e]; ring
    have prod : 0 < x * y := by linarith
    have nx : x ≠ 0 := left_ne_zero_of_mul (ne_of_gt prod)
    have ny : y ≠ 0 := right_ne_zero_of_mul (ne_of_gt prod)
    refine ⟨hn, |x|, |y|, z, abs_pos.mpr nx, abs_pos.mpr ny, ?_, ?_⟩
    · simpa only [sq_abs] using h
    · rw [← abs_mul, abs_of_pos prod, area]

theorem from_minimum
    (exists_good : ∀ n : ℕ, 0 < n → ∃ m ∈ ({1, 2, 3, 5} : Finset ℕ), triangle (m * n))
    (least_good : ∀ n m : ℕ, 0 < n → 0 < m → triangle (m * n) →
      (∀ k, 0 < k → k < m → ¬ triangle (k * n)) → m ∈ ({1, 2, 3, 5} : Finset ℕ)) :
    ∀ n : ℕ, 1 ≤ n → a n ∈ ({1, 2, 3, 5} : Finset ℕ) := by
  intro n hn
  obtain ⟨m, hm, ht⟩ := exists_good n hn
  have pm : 0 < m := by simp at hm; omega
  let S := {k : ℕ | 1 ≤ k ∧ IsCongruent (k * n)}
  have ex : S.Nonempty := ⟨m, pm, (signs (Nat.mul_pos pm hn)).mpr ht⟩
  have mem : a n ∈ S := Nat.sInf_mem ex
  obtain ⟨pk, tri⟩ := mem
  apply least_good n (a n) hn pk ((signs (Nat.mul_pos pk hn)).mp tri)
  intro k hk hklt eq
  have memk : k ∈ S := ⟨hk, (signs (Nat.mul_pos hk hn)).mpr eq⟩
  exact hklt.not_ge (Nat.sInf_le memk)

#print axioms signs
#print axioms from_minimum
end LeastCongruentCheck
