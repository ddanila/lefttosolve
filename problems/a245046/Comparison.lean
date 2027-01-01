import OMAStatements.S_oeis_a245046

/-!
Comparison of the fixed-index predicates. The two published finiteness
theorems are external inputs, represented explicitly as propositions.
-/
namespace FibComparison

open OMA.S_oeis_a245046

-- @xiaopengu114-lang, Bridge.lean, ae16dc281cbaaf2759e823f6b4a65efd2d8b5eeb
def catalogue (n : ℕ) : Set ℕ :=
  {k | (¬ ∃ m, Nat.fib m = k) ∧
    ∃ i j : ℕ, Nat.fib i ≠ Nat.fib j ∧ k ^ 2 + Nat.fib n ^ 2 = Nat.fib i * Nat.fib j}

-- @no-big-claims, OppositeParity.lean, 9e2d1dca421f3ebf021deaa0292e5ea685cf7c3a
def AllConstants : Prop :=
  ∀ C : ℕ, 1 ≤ C →
    {k : ℕ | (∀ m : ℕ, k ≠ Nat.fib m) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i ≤ j ∧ k ^ 2 + C = Nat.fib i * Nat.fib j}.Finite

theorem predicate (n : ℕ) : catalogue n = solutions n := rfl

theorem exactFixed :
    (∀ n : ℕ, 1 ≤ n → (catalogue n).Finite) ↔
      (type_of% @OMA.S_oeis_a245046.main) := Iff.rfl

theorem fromAllConstants (h : AllConstants) :
    type_of% @OMA.S_oeis_a245046.main := by
  intro n hn
  have hc : 0 < (Nat.fib n)^2 := pow_pos (Nat.fib_pos.mpr hn) 2
  apply (h _ hc).subset
  rintro k ⟨hk, i, j, _, e⟩
  have pos : 0 < Nat.fib i * Nat.fib j := by rw [← e]; omega
  have hi : 0 < Nat.fib i := Nat.pos_of_mul_pos_right pos
  have hj : 0 < Nat.fib j := Nat.pos_of_mul_pos_left pos
  refine ⟨fun m he => hk ⟨m, he.symm⟩, ?_⟩
  rcases le_total i j with hij | hji
  · exact ⟨i, j, Nat.fib_pos.mp hi, hij, e⟩
  · exact ⟨j, i, Nat.fib_pos.mp hj, hji, e.trans (mul_comm _ _)⟩

theorem positive (n k : ℕ) (hk : k ∈ solutions n) : 0 < k :=
  Nat.pos_of_ne_zero (fun e => hk.1 ⟨0, e.symm⟩)

theorem conditionalStatement :
    (∀ n : ℕ, 1 ≤ n → (solutions n).Nonempty → (solutions n).Finite) ↔
      (type_of% @OMA.S_oeis_a245046.main) := by
  refine ⟨fun h n hn => ?_, fun h n hn _ => h n hn⟩
  rcases (solutions n).eq_empty_or_nonempty with h0 | h1
  · rw [h0]; exact Set.finite_empty
  · exact h n hn h1

#print axioms predicate
#print axioms exactFixed
#print axioms fromAllConstants
#print axioms positive
#print axioms conditionalStatement

end FibComparison
