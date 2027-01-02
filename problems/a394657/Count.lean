import Spread

/-! Relating ordered and unordered pairs, with a possible diagonal term. -/
open Finset
open OMA.S_oeis_a394657

namespace PairDigits

/-- Count each pair by its smaller entry, including equal pairs. -/
noncomputable def count (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n+1)).filter fun i => InGrimm i ∧ InGrimm (2*n-i)).card

theorem ordered (a : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (2*n+1), a i * a (2*n-i)) + a n * a n =
    2 * ∑ i ∈ range (n+1), a i * a (2*n-i) := by
  let f := fun i => a i * a (2*n-i)
  have he : (∑ j ∈ range n, f (n+1+j)) = ∑ j ∈ range n, f j := by
    rw [← sum_range_reflect f n]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    dsimp [f]
    rw [show 2*n-(n+1+j) = n-1-j by omega, show 2*n-(n-1-j) = n+1+j by omega, mul_comm]
  change (∑ i ∈ range (2*n+1), f i) + a n * a n = 2 * ∑ i ∈ range (n+1), f i
  rw [show 2*n+1 = n+1+n by omega, sum_range_add f, he, sum_range_succ f,
    show f n = a n*a n by simp [f, show 2*n-n = n by omega]]
  omega

theorem counts_eq {a : ℕ → ℕ} {n N : ℕ} (hm : 2*n < N) (ha : ∀ i, a i ≤ 1)
    (he : ∀ i, i ≤ 2*n → (a i = 1 ↔ InGrimm i)) :
    pairs N a (2*n) + a n*a n = 2*count n := by
  classical
  rw [pairs_eq _ _ hm, ordered, count]
  congr 1
  have hs := Finset.sum_boole (R := ℕ) (fun i => InGrimm i ∧ InGrimm (2*n-i)) (range (n+1))
  simp only [Nat.cast_id] at hs
  rw [← hs]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have u := he i (by omega)
  have v := he (2*n-i) (by omega)
  have x := ha i
  have y := ha (2*n-i)
  by_cases hx : a i = 1
  · rw [if_congr (show (InGrimm i ∧ InGrimm (2*n-i)) ↔ a (2*n-i) = 1 by
      exact (and_iff_right (u.mp hx)).trans v.symm) rfl rfl, hx, one_mul]
    split <;> omega
  · rw [if_neg (fun h => hx (u.mpr h.1)), show a i = 0 by omega, zero_mul]

theorem marked_exact (r : ℕ) (hr : r ≤ 41200) :
    bit SmoothJumps.chain r = 1 ↔ InGrimm r := by
  rw [bit_iff]
  rcases le_or_gt r 41189 with h | h
  · exact SmoothJumps.exact_at _ h
  have hn : ¬ r.Prime := by
    rw [← SmoothJumps.sieve_iff (by decide : 41201 < (202+2)*(202+2)) (by omega : r < 41201)]
    interval_cases r <;> decide +kernel
  constructor
  · intro hm
    exact SmoothJumps.marked (by decide : 41201 < (202+2)*(202+2)) rfl
      SmoothJumps.certificate r (by omega) hm
  · intro ht
    cases ht with
    | start => omega
    | step _ _ _ pp _ _ _ => exact False.elim (hn pp)

theorem exact_count (n : ℕ) (hn : n ≤ 20600) :
    pairs 65536 (bit SmoothJumps.chain) (2*n) +
      bit SmoothJumps.chain n * bit SmoothJumps.chain n = 2*count n :=
  counts_eq (by omega) (bit_le _) (fun i hi => marked_exact i (by omega))

end PairDigits
