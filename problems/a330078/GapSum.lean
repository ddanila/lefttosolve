import Mathlib

/- Compare OEIS A330076–A330078 with D5.S3.Arith.ErdosNicolas.Basic
at the-omega-institute/trureturing commit d89d310fc52b31f6be3359832a1ecf46c7c14159. -/
namespace DivisorGaps

open Finset

theorem pairSum_eq (S : Finset ℕ) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), 1 / ((p.2 : ℚ) - (p.1 : ℚ))) =
    ∑ d ∈ S, ∑ e ∈ S, if d < e then ((e - d : ℕ) : ℚ)⁻¹ else 0 := by
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  by_cases h : d < e
  · simp [h, Nat.cast_sub h.le, one_div]
  · simp [h]

def pairSum (S : Finset ℕ) : ℚ :=
  ∑ d ∈ S, ∑ e ∈ S, if d < e then ((e - d : ℕ) : ℚ)⁻¹ else 0

/-- The unnormalized Erdős–Nicolas reciprocal divisor gap sum. -/
def hHat (n : ℕ) : ℚ := pairSum n.divisors

/-- The exceptional integers in the strengthened induction statement. -/
def exceptions : Finset ℕ :=
  {12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040}

/-- Strong induction target, including both strict exceptional inequalities. -/
def Good (n : ℕ) : Prop :=
  if n ∈ exceptions then
    (n.divisors.card : ℚ) < hHat n ∧ 7 * hHat n < 8 * (n.divisors.card : ℚ)
  else hHat n < (n.divisors.card : ℚ)

def H (k : ℕ) : ℚ :=
  ∑ p ∈ (k.divisors ×ˢ k.divisors).filter (fun p => p.1 < p.2), 1 / ((p.2 : ℚ) - (p.1 : ℚ))

theorem catalog_bound (bound : ∀ n : ℕ, 5040 < n → hHat n < (n.divisors.card : ℚ)) :
    ∀ n : ℕ, 5040 < n → H n < (n.divisors.card : ℚ) := by
  intro n hn
  unfold H
  rw [pairSum_eq]
  exact bound n hn

theorem catalog_exceptions (good : ∀ n : ℕ, 0 < n → Good n) :
    {k : ℕ | 0 < k ∧ H k > ((k.divisors.card : ℕ) : ℚ)} =
    (exceptions : Set ℕ) := by
  ext n
  change (0 < n ∧ H n > _) ↔ n ∈ exceptions
  unfold H
  rw [pairSum_eq]
  constructor
  · rintro ⟨hn, h⟩
    by_contra he
    have hg := good n hn
    rw [Good, if_neg he] at hg
    exact (not_lt_of_ge hg.le) h
  · intro he
    have hn : 0 < n := Nat.pos_of_ne_zero (by
      rintro rfl
      norm_num [exceptions] at he)
    have hg := good n hn
    rw [Good, if_pos he] at hg
    exact ⟨hn, hg.1⟩

#print axioms pairSum_eq
#print axioms catalog_bound
#print axioms catalog_exceptions

end DivisorGaps
