import Basis
import Binary

namespace A379819

open OMA.S_oeis_a379819

private theorem weight_even (n : ℕ) : weight (2 * n) = weight n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weight, if_neg (by omega), show 2 * n / 2 = n by omega,
      show 2 * n % 2 = 0 by omega, Nat.add_zero]

private theorem weight_odd (n : ℕ) : weight (2 * n + 1) = weight n + 1 := by
  rw [weight, if_neg (by omega), show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1) % 2 = 1 by omega]

private theorem edge_even (n : ℕ) (hn : 0 < n) : edge (2 * n) = (weight n + 1) * edge n := by
  rw [edge, if_neg (by omega), if_neg (by omega), show 2 * n / 2 = n by omega]

private theorem edge_odd (n : ℕ) : edge (2 * n + 1) = edge n := by
  rw [edge, if_neg (by omega), if_pos (by omega), show (2 * n + 1) / 2 = n by omega]

private theorem c_zero (n : ℕ) : c n 0 = edge n := by
  by_cases hn : n = 0
  · subst n
    rw [c, edge]
    simp
  · rw [c, if_neg hn, if_pos rfl]

private theorem c_odd (n j : ℕ) (hj : 0 < j) :
    c (2 * n + 1) j = c n j + ((weight n : ℚ) - j + 2) * c n (j - 1) := by
  rw [c, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (2 * n + 1) / 2 = n by omega]

private theorem c_even (n j : ℕ) (hn : 0 < n) (hj : 0 < j) :
    c (2 * n) j = ((weight n : ℚ) - j + 1) *
      (c n j + ((weight n : ℚ) - j + 2) * c n (j - 1)) +
      if j ≤ weight n then c n (j - 1) else 0 := by
  rw [c, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 2 * n / 2 = n by omega]

private theorem entry_above_weight (n k : ℕ) (hk : weight n < k) : entry b n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [entry_zero, if_neg (by omega)]
    · let h := n / 2
      have hh : h < n := by dsimp [h]; omega
      by_cases he : n % 2 = 0
      · have hr : n = 2 * h := by dsimp [h]; omega
        rw [hr, weight_even] at hk
        rw [hr, entry_even, ih h hh k hk, ih h hh (k + 1) (by omega)]
        ring
      · have hr : n = 2 * h + 1 := by dsimp [h]; omega
        rw [hr, weight_odd] at hk
        cases k with
        | zero => omega
        | succ k =>
          rw [hr, entry_odd_succ A379819Binary.binomialTransform, ih h hh k (by omega),
            ih h hh (k + 1) (by omega)]
          ring

private theorem entry_edge (n : ℕ) : entry b n (weight n) = edge n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have hw : weight 0 = 0 := by rw [weight]; simp
      have he : edge 0 = 1 := by rw [edge]; simp
      rw [hw, entry_zero, if_pos rfl, A379819Binary.b_zero, he]
      norm_num
    · let h := n / 2
      have hh : h < n := by dsimp [h]; omega
      by_cases he : n % 2 = 0
      · have hr : n = 2 * h := by dsimp [h]; omega
        rw [hr, weight_even, entry_even, entry_above_weight h (weight h + 1) (by omega), ih h hh,
          edge_even h (by omega)]
        push_cast
        ring
      · have hr : n = 2 * h + 1 := by dsimp [h]; omega
        rw [hr, weight_odd, entry_odd_succ A379819Binary.binomialTransform,
          entry_above_weight h (weight h + 1) (by omega), ih h hh, edge_odd]
        ring

/-- The complementary index converts the source recurrence into the two
polynomial transitions, including zeros beyond the end of a row. -/
theorem source_row (n j : ℕ) :
    c n j = if j ≤ weight n then entry b n (weight n - j) else 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hj : j = 0
    · subst j
      rw [c_zero, if_pos (Nat.zero_le _), Nat.sub_zero, entry_edge]
    by_cases hn : n = 0
    · subst n
      have hw : weight 0 = 0 := by rw [weight]; simp
      rw [hw, if_neg (by omega), c, if_pos rfl, if_neg hj]
    let h := n / 2
    have hh : h < n := by dsimp [h]; omega
    have ci (i : ℕ) := ih h hh i
    by_cases he : n % 2 = 0
    · have hr : n = 2 * h := by dsimp [h]; omega
      rw [hr, weight_even, c_even h j (by omega) (by omega), ci j, ci (j - 1)]
      by_cases hw : j ≤ weight h
      · rw [if_pos hw, if_pos (by omega : j - 1 ≤ weight h), if_pos hw,
          show weight h - (j - 1) = weight h - j + 1 by omega, entry_even,
          Nat.cast_sub hw]
        simp only [if_pos hw]
        ring
      · rw [if_neg hw, if_neg hw, if_neg hw]
        by_cases hs : j - 1 ≤ weight h
        · have hjw : j = weight h + 1 := by omega
          simp [hjw]
        · simp [hs]
    · have hr : n = 2 * h + 1 := by dsimp [h]; omega
      rw [hr, weight_odd, c_odd h j (by omega), ci j, ci (j - 1)]
      by_cases hw : j ≤ weight h
      · rw [if_pos hw, if_pos (by omega : j - 1 ≤ weight h), if_pos (by omega : j ≤ weight h + 1),
          show weight h - (j - 1) = weight h - j + 1 by omega,
          show weight h + 1 - j = weight h - j + 1 by omega,
          entry_odd_succ A379819Binary.binomialTransform, Nat.cast_sub hw]
      · rw [if_neg hw]
        by_cases hs : j ≤ weight h + 1
        · have hjw : j = weight h + 1 := by omega
          rw [hjw, if_pos (by omega), if_pos (by omega), show weight h + 1 - 1 = weight h by omega,
            Nat.sub_self, Nat.sub_self, entry_odd_zero A379819Binary.binomialTransform]
          push_cast
          ring
        · simp [hs, show ¬j - 1 ≤ weight h by omega]

end A379819
