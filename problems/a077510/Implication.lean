import Mathlib

/-!
Comparison for A077510 after 450. The input to the first transfer is the
gap bound in Lu and Deng, *An upper bound for the prime gap*, Theorem 1
(2020), https://arxiv.org/pdf/2007.15282#page=2.
-/

namespace A077510Check

/-- The gap to the prime following p is bounded by the prime count at p.
The proof below only needs a prime in the indicated interval. -/
def GapBound : Prop := ∀ p : ℕ, p.Prime →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q - p ≤ Nat.primeCounting p

theorem transfer (gap : GapBound) :
    ∀ k : ℕ, 450 < k →
      (5 < k → ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k) := by
  intro k _ h
  let P := (Finset.range (k + 1)).filter Nat.Prime
  have two : 2 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hn : P.Nonempty := ⟨_, two⟩
  let p := P.max' hn
  obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp (show p ∈ P from P.max'_mem hn)
  have hpk : p ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  obtain ⟨q, hq, hpq, hgap⟩ := gap p hp'
  have hkq : k < q := by
    by_contra! hle
    have mem : q ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hq⟩
    exact (not_le_of_gt hpq) (Finset.le_max' P q mem)
  have hm := Nat.monotone_primeCounting hpk
  exact ⟨q, hq, hkq, by omega⟩

/-- The first k after the split is composite. Six small primes suffice. -/
theorem first :
    ∃ q : ℕ, q.Prime ∧ 451 < q ∧ q ≤ 451 + Nat.primeCounting 451 := by
  have h : Nat.primeCounting 13 = 6 := by decide +kernel
  have hle := Nat.monotone_primeCounting (show 13 ≤ 451 by decide)
  exact ⟨457, by norm_num, by decide, by omega⟩

/-- The equality case in the OEIS comment. -/
theorem equality : 11 = 7 + Nat.primeCounting 7 ∧ Nat.Prime 11 := by decide +kernel

/- An independent derivation for the large inputs, using only the two bounds
on page 2 of Dusart, arXiv:1002.0442. The bounds are stated at integers. -/
open Real in
theorem large
    (upper : ∀ n : ℕ, 60184 < n →
      (n.primeCounting : ℝ) ≤ n / (log n - 11/10))
    (lower : ∀ n : ℕ, 5393 < n →
      (n : ℝ) / (log n - 1) < n.primeCounting)
    (k : ℕ) (hk : 60184 < k) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k := by
  let m := k.primeCounting
  let y := k + m
  have pos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hy : (y : ℝ) = (k : ℝ) + m := by simp [y]
  have logk : 4 < log (k : ℝ) := by
    have le : (2 : ℝ)^6 ≤ k := by exact_mod_cast (show 2^6 ≤ k by omega)
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 6) le
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have logy : log (k : ℝ) ≤ log y := log_le_log pos (by rw [hy]; simp)
  have up : (m : ℝ) * (log k - 11/10) ≤ k :=
    (le_div_iff₀ (by linarith : 0 < log (k : ℝ) - 11/10)).mp (upper k hk)
  have mn : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have half : (m : ℝ) ≤ (k : ℝ) / 2 := by nlinarith
  have y0 : 0 < (y : ℝ) := by linarith
  have logdiff : log y - log k ≤ 1 / 2 := by
    rw [← log_div y0.ne' pos.ne']
    apply (log_le_sub_one_of_pos (div_pos y0 pos)).trans
    have u : (y : ℝ) / k ≤ 3 / 2 := (div_le_iff₀ pos).mpr (by linarith)
    linarith
  have diff : m < y.primeCounting := by
    have lb := (div_lt_iff₀ (by linarith : 0 < log (y : ℝ) - 1)).mp
      (lower y (by unfold y; omega))
    by_contra! h
    have le : (y.primeCounting : ℝ) ≤ m := by exact_mod_cast h
    have hlt : (y : ℝ) < m * (log y - 1) :=
      lt_of_lt_of_le lb (mul_le_mul_of_nonneg_right le (by linarith))
    nlinarith [mul_le_mul_of_nonneg_right logdiff mn]
  change Nat.count Nat.Prime (k+1) < Nat.count Nat.Prime (y+1) at diff
  obtain ⟨q, ⟨a, b⟩, hq⟩ := Nat.exists_of_count_lt_count diff
  exact ⟨q, hq, a, Nat.le_of_lt_succ b⟩

end A077510Check

#print axioms A077510Check.transfer
#print axioms A077510Check.first
#print axioms A077510Check.equality
#print axioms A077510Check.large
