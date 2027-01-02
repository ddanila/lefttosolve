import Counts

/-!
For a fixed target, a deleted prime can destroy only one unordered pair.
This remains true for a double representation n + n. All deletions refer
to the original sequence. We never restart the greedy rule.
-/

namespace PairDigits

open OMA.S_oeis_a394657

def survives (n : ℕ) (D : Finset ℕ) : Prop :=
  ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p+q = 2*n ∧ p ∉ D ∧ q ∉ D

/-- The matching between the two summands makes the count exactly the
    minimum number of terms one must remove to destroy the target. -/
theorem deletion_number (n : ℕ) :
    IsLeast {k : ℕ | ∃ D : Finset ℕ, D.card = k ∧ ¬ survives n D} (count n) := by
  classical
  let L := (Finset.range (n+1)).filter fun i => InGrimm i ∧ InGrimm (2*n-i)
  have size : count n = L.card := rfl
  have mem : ∀ i, i ∈ L ↔ i ≤ n ∧ InGrimm i ∧ InGrimm (2*n-i) := by
    intro i
    simp [L]
  constructor
  · refine ⟨L, size.symm, ?_⟩
    rintro ⟨p, q, hp, hq, e, hp', hq'⟩
    by_cases h : p ≤ n
    · exact hp' ((mem p).mpr ⟨h, hp, by rwa [show 2*n-p = q by omega]⟩)
    · exact hq' ((mem q).mpr ⟨by omega, hq, by rwa [show 2*n-q = p by omega]⟩)
  · rintro k ⟨D, rfl, hD⟩
    rw [size]
    let f := fun i => if i ∈ D then i else 2*n-i
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hle, h1, h2⟩ := (mem i).mp hi
      change f i ∈ D
      unfold f
      split
      · assumption
      · by_contra hq
        exact hD ⟨i, 2*n-i, h1, h2, by omega, by assumption, hq⟩
    · intro i hi j hj he
      have h1 := ((mem i).mp hi).1
      have h2 := ((mem j).mp hj).1
      unfold f at he
      split_ifs at he <;> omega

/-- Every fixed set of at most k deletions leaves all targets representable. -/
def resilient (k : ℕ) : Prop := ∀ D : Finset ℕ, D.card ≤ k →
  ∀ n : ℕ, 10300 < n → n ≤ 20600 → survives n D

theorem resilience : IsGreatest {k : ℕ | resilient k} 52 := by
  constructor
  · intro D hD n lo hi
    by_contra h
    have h1 := (deletion_number n).2 (show D.card ∈ {k : ℕ | ∃ A : Finset ℕ,
      A.card = k ∧ ¬ survives n A} from ⟨D, rfl, h⟩)
    have h2 := (bound_and_equality n lo hi).1
    omega
  · intro k hk
    have h := (bound_and_equality 11021 (by decide) (by decide)).2.2.1.mpr (.inl rfl)
    obtain ⟨D, hd, hn⟩ := (deletion_number 11021).1
    by_contra ht
    exact hn (hk D (by omega) _ (by decide) (by decide))

end PairDigits
