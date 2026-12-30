import Mathlib

/-! Local observations about the last R2 step of A365740. -/

namespace A365740

theorem twice_totient_le {y : ℕ} (h : Even y) : 2 * y.totient ≤ y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rcases (even_iff_two_dvd.mp h) with ⟨m, rfl⟩
    by_cases hz : m = 0
    · simp [hz]
    rcases Nat.even_or_odd m with hm | hm
    · rw [Nat.totient_two_mul_of_even hm]
      have := ih m (by omega) hm
      omega
    · rw [Nat.totient_two_mul_of_odd hm]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le m)

theorem early_even {y p : ℕ} (he : Even y) (hy : y + 2 < 2 * p) :
    y.totient < p - 1 := by
  have := twice_totient_le he
  omega

theorem avoids_boxes_even {y : ℕ} (he : Even y)
    (h : ¬ ((y ≤ 31983 ∧ y.totient ≤ 30900) ∨ (y ≤ 32046 ∧ y.totient ≤ 16006))) :
    32014 ≤ y := by
  have := twice_totient_le he
  omega

open Finset

-- The final step under R2.H2, by @billylubanski.
def H2 : Prop :=
  ∀ n : ℕ, 31957 ≤ n →
    let P := (Icc 31957 n).filter Nat.Prime
    ∀ f : P → ℕ, StrictMono f →
      (∀ p : P, (p : ℕ) < f p ∧ f p ≤ n ∧ Nat.totient (f p) < (p : ℕ)-1) →
      (∀ p q : P, p < q → Nat.totient (f p) ≤ Nat.totient (f q)) →
      ∃ p : P, (f p ≤ 31983 ∧ Nat.totient (f p) ≤ 30900) ∨
           (f p ≤ 32046 ∧ Nat.totient (f p) ≤ 16006)

/-- For odd labels and sufficiently late even labels retain the totient check. -/
def Reduced : Prop :=
  ∀ n : ℕ, 31957 ≤ n →
    let P := (Icc 31957 n).filter Nat.Prime
    ∀ f : P → ℕ, StrictMono f →
      (∀ p : P, (p : ℕ) < f p ∧ f p ≤ n ∧ ((Even (f p) → 2 * (p : ℕ) ≤ f p + 2) →
        Nat.totient (f p) < (p : ℕ)-1)) →
      (∀ p q : P, p < q → Nat.totient (f p) ≤ Nat.totient (f q)) →
      ∃ p : P, (f p ≤ 31983 ∧ Nat.totient (f p) ≤ 30900) ∨
           (f p ≤ 32046 ∧ Nat.totient (f p) ≤ 16006)

theorem reduced_iff : Reduced ↔ H2 := by
  constructor
  · intro h n hn
    dsimp only
    intro f hf he ht
    exact h n hn f hf (fun p ↦ ⟨(he p).1, (he p).2.1, fun _ ↦ (he p).2.2⟩) ht
  · intro h n hn
    dsimp only
    intro f hf he ht
    apply h n hn f hf _ ht
    intro p
    refine ⟨(he p).1, (he p).2.1, ?_⟩
    by_cases cond : Even (f p) → 2 * (p : ℕ) ≤ f p + 2
    · exact (he p).2.2 cond
    push Not at cond
    exact early_even cond.1 cond.2

theorem prefix_even {p y : ℕ} (hp : 31957 ≤ p) (hy : y ≤ 63911)
    (he : Even y) : y.totient < p - 1 :=
  early_even he (by omega)

/-- Each composite label outside both boxes gets a prime color above
31957 and at most the label. Equal colors must strictly decrease in
totient as labels grow. There is no condition on how far apart the
primes assigned as colors are. -/
def Coloring : Prop := ∃ c : ℕ → ℕ,
    let good := fun y : ℕ => 31957 < y ∧ ¬ y.Prime ∧
        ¬ ((y ≤ 31983 ∧ y.totient ≤ 30900) ∨ (y ≤ 32046 ∧ y.totient ≤ 16006))
    (∀ y, good y → (c y).Prime ∧ 31957 < c y ∧ c y ≤ y) ∧
    ∀ x y, good x → good y → x < y → c x = c y → y.totient < x.totient

theorem color_suffices (h : Coloring) : H2 := by
  obtain ⟨c, hc, hdec⟩ := h
  intro n hn P f hf hv ht
  by_contra hb
  push Not at hb
  have good (p : P) : 31957 < f p ∧ ¬ (f p).Prime ∧
        ¬ ((f p ≤ 31983 ∧ (f p).totient ≤ 30900) ∨
           (f p ≤ 32046 ∧ (f p).totient ≤ 16006)) := by
    have le : 31957 ≤ p.val := (mem_Icc.mp (mem_filter.mp p.property).1).1
    have lt := (hv p).1
    refine ⟨le.trans_lt lt, ?_, ?_⟩
    · intro hy
      have hh := (hv p).2.2
      rw [Nat.totient_prime hy] at hh
      omega
    · have hp := hb p
      omega
  let g : P → P := fun p => ⟨c (f p), by
    obtain ⟨hp, hlo, hhi⟩ := hc _ (good p)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo.le, hhi.trans (hv p).2.1⟩,hp⟩⟩
  have ne (p q : P) (h : p < q) : g p ≠ g q := by
    intro heq
    have he : c (f p) = c (f q) := congrArg Subtype.val heq
    exact (hdec _ _ (good p) (good q) (hf h) he).not_ge (ht p q h)
  have hi : Function.Injective g := by
    intro p q eq
    exact le_antisymm (le_of_not_gt fun h => ne q p h eq.symm)
      (le_of_not_gt fun h => ne p q h eq)
  have h0 : 31957 ∈ P :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hn⟩, by norm_num⟩
  obtain ⟨p,hp⟩ := (Finite.surjective_of_injective hi) ⟨31957,h0⟩
  exact ((hc _ (good p)).2.1).ne' (congrArg Subtype.val hp)

end A365740
#print axioms A365740.twice_totient_le
#print axioms A365740.early_even
#print axioms A365740.avoids_boxes_even
#print axioms A365740.reduced_iff
#print axioms A365740.prefix_even
#print axioms A365740.color_suffices
