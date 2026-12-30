import Mathlib

/-!
OEIS A345647 R1.H1
A is from Sudharsan Rajendiran's statement and H1 is from @PaulClark4AWC's
reduction. Laishram and Shorey, IJNT 2 (2006), Theorem 1 and Corollary 0.1,
https://doi.org/10.1142/S1793042106000498 , supply the explicit input.
-/

namespace GrimmRange
open Finset

def A (n k : ℕ) : ℕ := ((Finset.Icc (n + 1) (n + k)).filter Nat.Prime).card

def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → n + 1 ≤ Nat.factorial (k - 1) → n < 19000000000 → A n k = 0 →
    k ≤ (∏ x ∈ Finset.Icc 1 k, (n + x)).primeFactors.card

def Match (n k : ℕ) : Prop :=
  ∃ P : ℕ → ℕ, Set.InjOn P (↑(Icc 1 k) : Set ℕ) ∧
    ∀ i ∈ Icc 1 k, (P i).Prime ∧ P i ∣ n + i

def TheoremOne : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → n ≤ 19236701629 →
    (∀ i ∈ Icc 1 k, 1 < n+i ∧ ¬(n+i).Prime) → Match n k

theorem composite {n k : ℕ} (hn : 1 ≤ n) (ha : A n k = 0) :
    ∀ i ∈ Icc 1 k, 1 < n+i ∧ ¬(n+i).Prime := by
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  refine ⟨by omega, fun hp => ?_⟩
  have hm : n+i ∈ (Icc (n+1) (n+k)).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp⟩
  unfold A at ha
  rw [card_eq_zero.mp ha] at hm
  exact notMem_empty _ hm

theorem count {n k : ℕ} (hn : 1 ≤ n) (hm : Match n k) :
    k ≤ (∏ x ∈ Finset.Icc 1 k, (n + x)).primeFactors.card := by
  obtain ⟨P,hi,hd⟩ := hm
  have hpos : (∏ x ∈ Icc 1 k, (n+x)) ≠ 0 :=
    (prod_pos (fun i _ => show 0 < n+i by omega)).ne'
  have sub : (Icc 1 k).image P ⊆ (∏ x ∈ Icc 1 k, (n+x)).primeFactors := by
    intro p hp
    obtain ⟨i,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hp',hd'⟩ := hd i hx
    exact Nat.mem_primeFactors.mpr ⟨hp',dvd_trans hd' (Finset.dvd_prod_of_mem _ hx),hpos⟩
  have h := card_le_card sub
  rw [card_image_of_injOn hi, Nat.card_Icc] at h
  simpa using h

theorem implication (external : TheoremOne) : H1 := by
  intro n k hn hk _ hN hA
  exact count hn (external n k hn hk (by omega) (composite hn hA))

#print axioms composite
#print axioms count
#print axioms implication

end GrimmRange
