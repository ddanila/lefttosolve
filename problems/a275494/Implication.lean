import OMAStatements.S_oeis_a275494
import Mathlib

/-!
Comparison with Damian Reda, *Infinitude and sharp concentration of primitive
weird numbers*, Theorem 1 and its immediate corollary (December 29, 2026).
See Erdos470Paper1Answer.lean at c598ee1d0e4e0f5975c49db808e818d5ccb89d43.
The analytic estimate itself is an explicit hypothesis here.
-/

namespace WeirdComparison

open Filter

def PrimitiveWeird (n : ℕ) : Prop :=
  n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird

def family (k : ℕ) : Set ℕ :=
  {m | PrimitiveWeird m ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m = 2^k * p * q}

noncomputable def W (k : ℕ) := (family k).ncard

theorem exactStatement (h : {n : ℕ | PrimitiveWeird n}.Infinite) :
    type_of% @OMA.S_oeis_a275494.main := h

theorem fromEventually (h : ∀ᶠ k in atTop, 0 < W k) :
    {n : ℕ | PrimitiveWeird n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨k, hk, hka⟩ := (h.and (eventually_ge_atTop a)).exists
  obtain ⟨m, hm⟩ : (family k).Nonempty := by
    by_contra hn
    simp [W, Set.not_nonempty_iff_eq_empty.mp hn] at hk
  obtain ⟨hw, p, q, hp, hq, _, _, rfl⟩ := hm
  refine ⟨_, hw, ?_⟩
  have hp' := hp.pos
  have hq' := hq.pos
  calc
    a ≤ k := hka
    _ < 2 ^ k := Nat.lt_two_pow_self
    _ ≤ 2 ^ k * p := Nat.le_mul_of_pos_right _ hp'
    _ ≤ 2 ^ k * p * q := Nat.le_mul_of_pos_right _ hq'

theorem fromPairCount
    (h : ∃ K : ℕ, ∀ k ≥ K, (2:ℝ)^k / (2^108 * k) ≤ W k) :
    type_of% @OMA.S_oeis_a275494.main := by
  apply exactStatement
  apply fromEventually
  obtain ⟨K, hK⟩ := h
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with k hk hpos
  have hw : (0 : ℝ) < W k := lt_of_lt_of_le (by positivity) (hK k hk)
  exact_mod_cast hw

#print axioms exactStatement
#print axioms fromPairCount

end WeirdComparison
