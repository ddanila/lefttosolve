import Mathlib

namespace Erdos99Local

open Finset

variable {X Λ E : Type*}

/-- The stress-weighted order n term of the quadratic displacement. -/
def stressCoeff (Q : Λ → X → X → ℝ) (u : ℕ → X) (l : Λ) (n : ℕ) :=
  ∑ i ∈ range (n+1), Q l (u i) (u (n-i))

/-- Once lower orders are in the kernel, only the middle term can survive. -/
theorem stress_middle (Q : Λ → X → X → ℝ) (u : ℕ → X) (l : Λ) (n : ℕ)
    (sym : ∀ x y, Q l x y = Q l y x)
    (kill : ∀ i, 2*i < n → ∀ y, Q l (u i) y = 0) :
    stressCoeff Q u l n = if 2*(n/2) = n then Q l (u (n/2)) (u (n/2)) else 0 := by
  unfold stressCoeff
  rw [sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega))]
  · split
    · congr 2
      omega
    · rw [kill (n/2) (by omega)]
  · intro i hi hne
    simp only [mem_range] at hi
    by_cases h : 2*i < n
    · exact kill i h _
    · rw [sym, kill (n-i) (by omega)]

/-- A zero diagonal of a positive semidefinite form is in its kernel.
Only the quadratic expansion on lines is needed. -/
theorem stress_kernel (q : X → X → ℝ)
    (line : ∀ x y t, 0 ≤ q x x + 2*t*q x y + t^2*q y y)
    (x : X) (hx : q x x = 0) (y : X) : q x y = 0 := by
  have hy : 0 ≤ q y y := by simpa using line y y 0
  have hp : 0 < q y y + 1 := by linarith
  have h := line x y (-q x y / (q y y + 1))
  rw [hx] at h
  field_simp at h
  by_contra hn
  nlinarith [sq_pos_of_ne_zero hn, mul_nonneg (sq_nonneg (q x y)) hy]

/-- At step n the constraints in S n have vanishing coefficients through
order n. Every stress that survives a step has zero pairing at that order.
We can therefore bound the next stress pairing before choosing the next
displacement coefficient. -/
theorem stress_invariant (Q : Λ → X → X → ℝ) (u : ℕ → X)
    (S : ℕ → Finset E) (supported : Λ → Finset E → Prop)
    (sym : ∀ l x y, Q l x y = Q l y x)
    (initial : ∀ l y, Q l (u 0) y = 0)
    (restrict : ∀ n l, supported l (S (n+1)) → supported l (S n))
    (psd : ∀ n l, supported l (S n) →
      ∀ x y t, 0 ≤ Q l x x + 2*t*Q l x y + t^2*Q l y y)
    (zero : ∀ n l, supported l (S (n+1)) → stressCoeff Q u l (n+1) = 0) :
    ∀ n l, supported l (S n) → ∀ i, 2*i ≤ n → ∀ y, Q l (u i) y = 0 := by
  intro n
  induction n with
  | zero =>
    intro l _ i hi
    have : i = 0 := by omega
    subst i
    exact initial l
  | succ n ih =>
    intro l hl i hi
    have prev := ih l (restrict n l hl)
    by_cases h : 2*i ≤ n
    · exact prev i h
    have hz := zero n l hl
    rw [stress_middle Q u l (n+1) (sym l) (fun j hj => prev j (by omega)),
        if_pos (by omega), show (n+1)/2 = i by omega] at hz
    exact stress_kernel (Q l) (psd _ l hl) _ hz

/-- If each nonempty survivor set admits a stress detecting the most
recent coefficient, the survivor count drops at every doubling. -/
theorem stress_termination (Q : Λ → X → X → ℝ) (u : ℕ → X)
    (S : ℕ → Finset E) (supported : Λ → Finset E → Prop)
    (sym : ∀ l x y, Q l x y = Q l y x)
    (initial : ∀ l y, Q l (u 0) y = 0)
    (restrict : ∀ n l, supported l (S (n+1)) → supported l (S n))
    (psd : ∀ n l, supported l (S n) →
      ∀ x y t, 0 ≤ Q l x x + 2*t*Q l x y + t^2*Q l y y)
    (zero : ∀ n l, supported l (S (n+1)) → stressCoeff Q u l (n+1) = 0)
    (nested : Antitone S)
    (detect : ∀ n, 0 < n → (S n).Nonempty →
      ∃ l, supported l (S n) ∧ 0 < Q l (u n) (u n)) :
    S (2 ^ (S 1).card) = ∅ := by
  have inv := stress_invariant Q u S supported sym initial restrict psd zero
  have bound (k : ℕ) : (S (2^k)).card ≤ (S 1).card - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      have sub : S (2*2^k) ⊆ S (2^k) := nested (by omega)
      by_cases h : (S (2^k)).Nonempty
      · obtain ⟨l, hl, hp⟩ := detect (2^k) (by positivity) h
        have ne : S (2*2^k) ≠ S (2^k) := by
          intro he
          rw [← he] at hl
          exact hp.ne' (inv _ l hl (2^k) le_rfl _)
        have lt := card_lt_card (show S (2*2^k) ⊂ S (2^k) from
          ⟨sub, fun back => ne (Subset.antisymm sub back)⟩)
        omega
      · have empty := not_nonempty_iff_eq_empty.mp h
        have := card_le_card sub
        rw [empty, card_empty] at this
        omega
  apply card_eq_zero.mp
  simpa using bound (S 1).card

#print axioms stress_invariant
#print axioms stress_termination
end Erdos99Local
