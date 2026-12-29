import Mathlib

/-!
OEIS A320447. Statement by @unserus, residual step by @Interne52105110.
The input is the theorem on p. 210 of Deshouillers, Granville, Narkiewicz
and Pomerance, An upper bound in Goldbach's problem (1993).
-/

namespace GoldbachCheck

def a320447Set : Set ℕ :=
  {n | 3 ≤ n ∧ ∀ p : ℕ, p.Prime → n ≤ 2 * p → p < n → (n - p).Prime}

def H2 : Prop :=
  ∀ n : ℕ, 210 < n → (Even n ∨ ((n / 2).Prime ∧ (n - 2).Prime ∧ n % 12 = 3)) →
    n ∉ a320447Set

/-- Write each unordered pair with its smaller prime first, including ties. -/
def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n+1)).product (Finset.range (n+1))).filter
    fun t => t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ t.1 + t.2 = n

def candidates (n : ℕ) :=
  Nat.primesLE (n-2) \ Nat.primesLE ((n-1)/2)

def Published : Prop :=
  ∀ n : ℕ, 0 < n → (pairs n).card =
    Nat.primeCounting (n-2) - Nat.primeCounting ((n-1)/2) → n ≤ 210

theorem mem_candidates {n q : ℕ} (hn : 3 ≤ n) :
    q ∈ candidates n ↔ q.Prime ∧ n ≤ 2*q ∧ q ≤ n-2 := by
  simp only [candidates, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨ha, hp⟩, hb⟩
    exact ⟨hp, by by_contra hc; exact hb ⟨by omega, hp⟩, ha⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨hu, hp⟩, fun h => by omega⟩

theorem equality {n : ℕ} (h : n ∈ a320447Set) :
    (pairs n).card = Nat.primeCounting (n-2) - Nat.primeCounting ((n-1)/2) := by
  obtain ⟨hn, rule⟩ := h
  have hc : (candidates n).card =
      Nat.primeCounting (n-2) - Nat.primeCounting ((n-1)/2) := by
    unfold candidates
    rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono (by omega))]
    simp
  rw [← hc]
  apply Finset.card_bij (fun t _ => t.2)
  · rintro ⟨p,q⟩ ht
    obtain ⟨_, hp, hq, hl, he⟩ := Finset.mem_filter.mp ht
    change p.Prime at hp
    change q.Prime at hq
    change p ≤ q at hl
    change p + q = n at he
    have := hp.two_le
    exact (mem_candidates hn).mpr ⟨hq, by omega, by omega⟩
  · rintro ⟨p,q⟩ ht ⟨a,b⟩ hu hq
    have he : p+q=n := (Finset.mem_filter.mp ht).2.2.2.2
    have he' : a+b=n := (Finset.mem_filter.mp hu).2.2.2.2
    change q = b at hq
    exact Prod.ext (by change p = a; omega) hq
  · intro q hq
    obtain ⟨hp, hl, hu⟩ := (mem_candidates hn).mp hq
    refine ⟨(n-q, q), ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, rule q hp hl (by omega), hp, ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩
    · change n - q ≤ q
      omega
    · change n - q + q = n
      omega

theorem residual (h : Published) : H2 := by
  intro n hn _ hm
  exact (not_le_of_gt hn) (h n (by omega) (equality hm))

#print axioms equality
#print axioms residual

end GoldbachCheck
