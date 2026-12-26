import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H2_R1

/-!
For a positive square n, both σ(n) and σ(n^τ(n)) are odd. The proposed
identity would therefore make σ(σ(n)^τ(n)) odd as well. Applying the
odd-input lemma of @bigdegenenergy to this last sum forces σ(n)^τ(n)
to be a square. We check that necessary condition on the eight even
squares at most 300, without enumerating divisors of the large powers.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.R_mse_1402023_R1_H1_R1_H1_R1

private theorem odd_sigma_square (m : ℕ) (hm : 0 < m) : Odd (σ 1 (m ^ 2)) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    rw [← pow_mul, sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd]
    rcases hp.eq_two_or_odd with rfl | po
    · have h : (Finset.range (e * 2 + 1)).filter (fun i => Odd (2 ^ i)) = {0} := by
        ext i
        cases i with
        | zero => simp
        | succ i =>
          have : Even (2 ^ (i + 1)) := by rw [pow_succ]; exact even_two.mul_left _
          simp [Nat.not_odd_iff_even.mpr this]
      rw [h, Finset.card_singleton]
      exact odd_one
    · rw [Finset.filter_true_of_mem (fun i _ => (Nat.odd_iff.mpr po).pow), Finset.card_range]
      exact ⟨e, by omega⟩
  | zero => omega
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hab.pow_left 2).pow_right 2)]
    exact (iha (by omega)).mul (ihb (by omega))

private theorem square_required (m : ℕ) (hm : 0 < m) (d : ℕ)
    (id : σ 1 ((σ 1 (m ^ 2)) ^ d) = (2 ^ (d + 1) - 1) * σ 1 ((m ^ 2) ^ d)) :
    IsSquare ((σ 1 (m ^ 2)) ^ d) := by
  apply isSquare_of_odd_sigma _ (odd_sigma_square m hm).pow
  rw [id, pow_right_comm m 2 d]
  have h : Odd (2 ^ (d + 1) - 1) := by
    rw [pow_succ]
    have := pow_pos (by decide : 0 < (2 : ℕ)) d
    exact ⟨2 ^ d - 1, by omega⟩
  exact h.mul (odd_sigma_square _ (pow_pos hm d))

set_option maxRecDepth 8192 in
private theorem check : ∀ i : Fin 9, 0 < i.val →
    let n := (2 * i.val) ^ 2
    let x := (∑ j ∈ n.divisors, j) ^ n.divisors.card
    x.sqrt * x.sqrt ≠ x := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n a r le ha even hr eq id
  obtain ⟨k, rfl⟩ := even
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let i := 2 ^ j * r
  have ir : 0 < r := by obtain ⟨t, ht⟩ := hr; omega
  have hi : 0 < i := Nat.mul_pos (by positivity) ir
  have form : n = (2 * i) ^ 2 := by rw [eq, pow_add, pow_succ']; unfold i; ring
  have small : i < 9 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 2 * 9 ≤ 2 * i by omega) 2
    omega
  rw [form] at id
  have sq := square_required (2 * i) (by positivity) (σ 0 ((2 * i) ^ 2)) id
  rw [sigma_one_apply, sigma_zero_apply] at sq
  have bad := check ⟨i,small⟩ hi
  dsimp only at bad
  obtain ⟨y, hy⟩ := sq
  rw [hy, Nat.sqrt_eq] at bad
  exact bad rfl
