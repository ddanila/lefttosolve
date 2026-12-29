import Mathlib

/-!
Comparison with Julia Stadlmann, On the mean square gap between primes,
arXiv:2212.10867v2, Theorem 1. The estimate itself is a hypothesis.
The definition by @jsnider3 and H1 by @Cameron-Lyons are from Left to Solve.
-/

namespace A064337Check

def primeAtLeast (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes n)

def H1 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ,
    (∑ q ∈ (Finset.range N).filter Nat.Prime, (primeAtLeast (q + 1) - q)^2)^4
      ≤ C * N^5

def gaps (N : ℕ) : ℕ :=
  ∑ q ∈ (Finset.range N).filter Nat.Prime, (primeAtLeast (q + 1) - q)^2

/-- The gap is taken to the next prime even when it exceeds the cutoff. -/
theorem nextPrime (q : ℕ) :
    IsLeast {p : ℕ | q < p ∧ p.Prime} (primeAtLeast (q+1)) :=
  ⟨Nat.find_spec (Nat.exists_infinite_primes (q+1)),
    fun _ h => Nat.find_min' (Nat.exists_infinite_primes (q+1)) h⟩

theorem gaps_mono : Monotone gaps := by
  intro m n h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono h)
  · intros
    exact Nat.zero_le _

/-- Theorem 1 with x restricted to natural numbers. Using x+1 in gaps
includes the final term whose left endpoint equals x. -/
def Stadlmann : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    (gaps (x+1) : ℝ) ≤ K * (x : ℝ) ^ ((1.23 : ℝ) + ε)

theorem fromStadlmann (hyp : Stadlmann) : H1 := by
  obtain ⟨K, hK, x₀, hx⟩ := hyp (1/50) (by norm_num)
  refine ⟨max ⌈K^4⌉₊ (gaps x₀ ^ 4), ?_⟩
  intro N
  change gaps N ^ 4 ≤ _
  by_cases hn : x₀ ≤ N
  · have h : (gaps N : ℝ) ≤ K * (N : ℝ) ^ ((1.23 : ℝ) + 1/50) :=
      le_trans (Nat.cast_le.mpr (gaps_mono (Nat.le_succ N))) (hx N hn)
    have h' := pow_le_pow_left₀ (by positivity) h 4
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N),
      show ((1.23 : ℝ) + 1/50) * (4 : ℕ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h'
    have h'' : (gaps N : ℝ)^4 ≤ (⌈K^4⌉₊ : ℝ) * (N : ℝ)^5 :=
      h'.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    have hb : gaps N ^ 4 ≤ ⌈K^4⌉₊ * N^5 := by exact_mod_cast h''
    exact hb.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · by_cases hz : N = 0
    · simp [hz, gaps]
    have h₁ : 1 ≤ N ^ 5 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hz)
    exact (Nat.pow_le_pow_left (gaps_mono (by omega : N ≤ x₀)) 4).trans
      ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ h₁))

#print axioms nextPrime
#print axioms fromStadlmann

end A064337Check
