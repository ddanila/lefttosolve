import Statement
import Tail

namespace A339752

open OMA.S_oeis_a339752

/-- Count complete ten-number blocks, then the final partial block. -/
def fastCount (d n : ℕ) : ℕ :=
  if n < 10 then
    if 0 < d ∧ d ≤ n then 1 else 0
  else
    let q := n / 10
    let r := n % 10
    10 * fastCount d (q - 1) + (r + 1) * digitCount d q +
      (q - 1) + (if 0 < d then 1 else 0) + (if d ≤ r then 1 else 0)
termination_by n
decreasing_by omega

private theorem fast_small (d n : ℕ) (hn : n < 10) :
    fastCount d n = if 0 < d ∧ d ≤ n then 1 else 0 := by
  rw [fastCount, if_pos hn]

private theorem fast_block (d q r : ℕ) (hq : 0 < q) (hr : r < 10) :
    fastCount d (10 * q + r) =
      10 * fastCount d (q - 1) + (r + 1) * digitCount d q +
        (q - 1) + (if 0 < d then 1 else 0) + (if d ≤ r then 1 else 0) := by
  rw [fastCount, if_neg (by omega), show (10 * q + r) / 10 = q by omega,
    show (10 * q + r) % 10 = r by omega]

private theorem digitCount_snoc (d q r : ℕ) (hq : 0 < q) (hr : r < 10) :
    digitCount d (10 * q + r) = digitCount d q + if d = r then 1 else 0 := by
  unfold digitCount
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 10 * q + r)]
  rw [show (10 * q + r) / 10 = q by omega, show (10 * q + r) % 10 = r by omega]
  by_cases he : d = r
  · subst d
    simp [Nat.add_comm]
  · simp [he, Ne.symm he]

private theorem digitCount_small (d n : ℕ) (hn : 0 < n) (hn' : n < 10) :
    digitCount d n = if d = n then 1 else 0 := by
  by_cases he : d = n
  · subst d
    simp [digitCount, Nat.digits_of_lt 10 n (by omega) hn']
  · simp [digitCount, Nat.digits_of_lt 10 n (by omega) hn', he, Ne.symm he]

private theorem indicator_step (d r : ℕ) :
    (if d ≤ r + 1 then 1 else 0 : ℕ) =
      (if d ≤ r then 1 else 0) + (if d = r + 1 then 1 else 0) := by
  by_cases h : d ≤ r
  · simp [h, show d ≤ r + 1 by omega, show d ≠ r + 1 by omega]
  · by_cases he : d = r + 1
    · simp [he]
    · simp [h, he, show ¬d ≤ r + 1 by omega]

theorem fastCount_succ (d : ℕ) (hd : d < 10) (n : ℕ) :
    fastCount d (n + 1) = fastCount d n + digitCount d (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 9
    · rw [fast_small _ _ (by omega), fast_small _ _ (by omega),
        digitCount_small _ _ (by omega) (by omega)]
      by_cases hd0 : 0 < d
      · simp only [hd0, true_and]
        exact indicator_step d n
      · have he : d = 0 := by omega
        simp [he]
    by_cases h9 : n = 9
    · subst n
      rw [show 9 + 1 = 10 * 1 + 0 by decide, fast_block _ _ _ (by decide) (by decide),
        digitCount_snoc _ _ _ (by decide) (by decide), fast_small _ _ (by decide),
        fast_small _ _ (by decide)]
      by_cases h0 : d = 0
      · simp [h0]
      · simp [h0, show 0 < d by omega, show d ≤ 9 by omega, show ¬d ≤ 0 by omega, Nat.add_comm]
    have hq : 0 < n / 10 := by omega
    have hr : n % 10 < 10 := Nat.mod_lt _ (by decide)
    let q := n / 10
    let r := n % 10
    have he : n = 10 * q + r := by dsimp [q, r]; omega
    have hq' : 0 < q := hq
    have hr' : r < 10 := hr
    by_cases hlast : r = 9
    · have he' : n + 1 = 10 * (q + 1) + 0 := by omega
      have hrec := ih (q - 1) (by dsimp [q]; omega)
      rw [show q - 1 + 1 = q by omega] at hrec
      rw [he', fast_block _ _ _ (by omega) (by decide), digitCount_snoc _ _ _ (by omega) (by decide),
        he, fast_block d q r hq' hr', hlast, show q + 1 - 1 = q by omega, hrec]
      by_cases h0 : d = 0
      · simp [h0]
        omega
      · simp [h0, show d ≤ 9 by omega, show ¬d ≤ 0 by omega]
        omega
    · have he' : n + 1 = 10 * q + (r + 1) := by omega
      rw [he', fast_block d q (r + 1) hq' (by omega),
        digitCount_snoc d q (r + 1) hq' (by omega),
        he, fast_block d q r hq' hr', indicator_step d r, Nat.add_mul, Nat.one_mul]
      omega

theorem fastCount_eq (d : ℕ) (hd : d < 10) (n : ℕ) : fastCount d n = cumulative d n := by
  induction n with
  | zero => rw [fast_small _ _ (by decide), cumulative]; split <;> omega
  | succ n ih => rw [fastCount_succ d hd, cumulative, ih]

end A339752
