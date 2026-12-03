import OMAReductions.R_oeis_a257497_R1

open OMA.S_oeis_a257497

private def pent (z : ℤ) : ℤ := z * (3 * z - 1) / 2

private theorem abs_le_pent (z : ℤ) : |z| ≤ pent z := by
  unfold pent
  apply (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 2)).2
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]
    by_cases hz : z = 0
    · simp [hz]
    · have hp : 1 ≤ z := by omega
      nlinarith [mul_nonneg h (show 0 ≤ z - 1 by omega)]
  · rw [abs_of_neg h]
    nlinarith [sq_nonneg z]

private theorem representationsFinite (n : ℕ) :
    {t : ℕ × ℤ | P n t.1 t.2}.Finite := by
  apply ((Set.finite_Icc (a := (0 : ℕ)) (b := n)).prod
    (Set.finite_Icc (a := -(n : ℤ)) (b := (n : ℤ)))).subset
  rintro ⟨m, z⟩ ⟨_, _, he⟩
  change (m : ℤ) + pent z = n at he
  have hp := abs_le_pent z
  have hn := abs_nonneg z
  have hm : (m : ℤ) ≤ n := by omega
  have hz : |z| ≤ (n : ℤ) := by omega
  exact ⟨⟨Nat.zero_le _, by exact_mod_cast hm⟩, abs_le.mp hz⟩

private def term (n : ℕ) (z : ℤ) : ℕ := Int.toNat ((n : ℤ) - pent z)

private def twinBlocks : ℕ → List ℕ
  | 0 => [3, 2, 1, 2, 3, 0, 3, 0, 1, 0, 0, 2, 1, 0, 0, 2, 3, 0, 0, 0, 1, 2, 1, 0, 0, 2, 3, 0, 0, 0]
  | 1 => [1, 2, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0]
  | 2 => [0, 0, 0, 2, 0, 0, 3, 0, 3, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => [1, 2, 1, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 3, 0, 1, 0]
  | 4 => [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 2, 3, 0, 3, 0, 0, 0]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0]
  | 6 => [1, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  | 7 => [0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 3, 0, 1, 0]
  | 8 => [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0]
  | 9 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0]
  | 10 => [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 11 => [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 12 => [0, 2, 1, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 2, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0]
  | 13 => [0, 0, 1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0]
  | 14 => [0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0]
  | 15 => [1, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 1, 2, 0, 2, 3, 0, 0, 0, 0, 0]
  | 16 => [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0]
  | 17 => [0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0]
  | 18 => [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0]
  | 19 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 20 => [0, 0, 1, 0, 3, 0, 0, 0, 3, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0]
  | 21 => [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0]
  | 22 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0]
  | 23 => [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0]
  | 24 => [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 0, 0, 0]
  | 25 => [0, 2, 0, 2, 3, 0, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0]
  | 26 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 27 => [0, 0, 1, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0]
  | 28 => [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 29 => [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0]
  | 30 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 31 => [0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0]
  | 32 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0]
  | 33 => [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 34 => [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0]
  | 35 => [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0]
  | 36 => [1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]
  | 37 => [0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 38 => [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0]
  | 39 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 40 => [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0]
  | 41 => [1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 42 => [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]
  | 43 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]
  | 44 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]
  | 45 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]
  | 46 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 47 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]
  | 48 => [0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0]
  | 49 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 50 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 0, 3, 0]
  | 51 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 52 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]
  | 53 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 54 => [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 55 => [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 56 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0]
  | 57 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 58 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 59 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 60 => [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 61 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]
  | 62 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 63 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 64 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]
  | 65 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 66 => [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0]
  | 67 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]
  | 68 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 69 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 70 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 71 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 72 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 73 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  | 74 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 75 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 76 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 77 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0]
  | 78 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 79 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 80 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 81 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 82 => [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 83 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 84 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 85 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 86 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 87 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 88 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 89 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 90 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 91 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 92 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 93 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 94 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 95 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 96 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 97 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 98 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 99 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

private def twinCode (m : ℕ) : ℕ := (twinBlocks (m / 30)).getD (m % 30) 0

private def checkTwin (m code : ℕ) : Bool :=
  if code = 0 then true else
    let r := code - 1
    decide (r ≤ 2 ∧ (9*m+3*r-1).Prime ∧ (9*m+3*r+1).Prime)

private def checkedTwinBlock (k : ℕ) : Bool :=
  (List.range 30).all fun i => checkTwin (30 * k + i) ((twinBlocks k).getD i 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_0 : checkedTwinBlock 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_1 : checkedTwinBlock 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_2 : checkedTwinBlock 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_3 : checkedTwinBlock 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_4 : checkedTwinBlock 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_5 : checkedTwinBlock 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_6 : checkedTwinBlock 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_7 : checkedTwinBlock 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_8 : checkedTwinBlock 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_9 : checkedTwinBlock 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_10 : checkedTwinBlock 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_11 : checkedTwinBlock 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_12 : checkedTwinBlock 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_13 : checkedTwinBlock 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_14 : checkedTwinBlock 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_15 : checkedTwinBlock 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_16 : checkedTwinBlock 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_17 : checkedTwinBlock 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_18 : checkedTwinBlock 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_19 : checkedTwinBlock 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_20 : checkedTwinBlock 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_21 : checkedTwinBlock 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_22 : checkedTwinBlock 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_23 : checkedTwinBlock 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_24 : checkedTwinBlock 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_25 : checkedTwinBlock 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_26 : checkedTwinBlock 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_27 : checkedTwinBlock 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_28 : checkedTwinBlock 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_29 : checkedTwinBlock 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_30 : checkedTwinBlock 30 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_31 : checkedTwinBlock 31 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_32 : checkedTwinBlock 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_33 : checkedTwinBlock 33 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_34 : checkedTwinBlock 34 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_35 : checkedTwinBlock 35 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_36 : checkedTwinBlock 36 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_37 : checkedTwinBlock 37 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_38 : checkedTwinBlock 38 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_39 : checkedTwinBlock 39 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_40 : checkedTwinBlock 40 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_41 : checkedTwinBlock 41 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_42 : checkedTwinBlock 42 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_43 : checkedTwinBlock 43 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_44 : checkedTwinBlock 44 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_45 : checkedTwinBlock 45 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_46 : checkedTwinBlock 46 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_47 : checkedTwinBlock 47 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_48 : checkedTwinBlock 48 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_49 : checkedTwinBlock 49 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_50 : checkedTwinBlock 50 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_51 : checkedTwinBlock 51 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_52 : checkedTwinBlock 52 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_53 : checkedTwinBlock 53 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_54 : checkedTwinBlock 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_55 : checkedTwinBlock 55 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_56 : checkedTwinBlock 56 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_57 : checkedTwinBlock 57 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_58 : checkedTwinBlock 58 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_59 : checkedTwinBlock 59 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_60 : checkedTwinBlock 60 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_61 : checkedTwinBlock 61 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_62 : checkedTwinBlock 62 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_63 : checkedTwinBlock 63 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_64 : checkedTwinBlock 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_65 : checkedTwinBlock 65 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_66 : checkedTwinBlock 66 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_67 : checkedTwinBlock 67 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_68 : checkedTwinBlock 68 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_69 : checkedTwinBlock 69 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_70 : checkedTwinBlock 70 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_71 : checkedTwinBlock 71 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_72 : checkedTwinBlock 72 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_73 : checkedTwinBlock 73 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_74 : checkedTwinBlock 74 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_75 : checkedTwinBlock 75 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_76 : checkedTwinBlock 76 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_77 : checkedTwinBlock 77 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_78 : checkedTwinBlock 78 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_79 : checkedTwinBlock 79 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_80 : checkedTwinBlock 80 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_81 : checkedTwinBlock 81 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_82 : checkedTwinBlock 82 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_83 : checkedTwinBlock 83 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_84 : checkedTwinBlock 84 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_85 : checkedTwinBlock 85 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_86 : checkedTwinBlock 86 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_87 : checkedTwinBlock 87 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_88 : checkedTwinBlock 88 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_89 : checkedTwinBlock 89 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_90 : checkedTwinBlock 90 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_91 : checkedTwinBlock 91 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_92 : checkedTwinBlock 92 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_93 : checkedTwinBlock 93 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_94 : checkedTwinBlock 94 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_95 : checkedTwinBlock 95 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_96 : checkedTwinBlock 96 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_97 : checkedTwinBlock 97 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_98 : checkedTwinBlock 98 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem twinChunk_99 : checkedTwinBlock 99 = true := by decide +kernel

private theorem twinChunks (k : ℕ) (hk : k < 100) : checkedTwinBlock k = true := by
  interval_cases k
  · exact twinChunk_0
  · exact twinChunk_1
  · exact twinChunk_2
  · exact twinChunk_3
  · exact twinChunk_4
  · exact twinChunk_5
  · exact twinChunk_6
  · exact twinChunk_7
  · exact twinChunk_8
  · exact twinChunk_9
  · exact twinChunk_10
  · exact twinChunk_11
  · exact twinChunk_12
  · exact twinChunk_13
  · exact twinChunk_14
  · exact twinChunk_15
  · exact twinChunk_16
  · exact twinChunk_17
  · exact twinChunk_18
  · exact twinChunk_19
  · exact twinChunk_20
  · exact twinChunk_21
  · exact twinChunk_22
  · exact twinChunk_23
  · exact twinChunk_24
  · exact twinChunk_25
  · exact twinChunk_26
  · exact twinChunk_27
  · exact twinChunk_28
  · exact twinChunk_29
  · exact twinChunk_30
  · exact twinChunk_31
  · exact twinChunk_32
  · exact twinChunk_33
  · exact twinChunk_34
  · exact twinChunk_35
  · exact twinChunk_36
  · exact twinChunk_37
  · exact twinChunk_38
  · exact twinChunk_39
  · exact twinChunk_40
  · exact twinChunk_41
  · exact twinChunk_42
  · exact twinChunk_43
  · exact twinChunk_44
  · exact twinChunk_45
  · exact twinChunk_46
  · exact twinChunk_47
  · exact twinChunk_48
  · exact twinChunk_49
  · exact twinChunk_50
  · exact twinChunk_51
  · exact twinChunk_52
  · exact twinChunk_53
  · exact twinChunk_54
  · exact twinChunk_55
  · exact twinChunk_56
  · exact twinChunk_57
  · exact twinChunk_58
  · exact twinChunk_59
  · exact twinChunk_60
  · exact twinChunk_61
  · exact twinChunk_62
  · exact twinChunk_63
  · exact twinChunk_64
  · exact twinChunk_65
  · exact twinChunk_66
  · exact twinChunk_67
  · exact twinChunk_68
  · exact twinChunk_69
  · exact twinChunk_70
  · exact twinChunk_71
  · exact twinChunk_72
  · exact twinChunk_73
  · exact twinChunk_74
  · exact twinChunk_75
  · exact twinChunk_76
  · exact twinChunk_77
  · exact twinChunk_78
  · exact twinChunk_79
  · exact twinChunk_80
  · exact twinChunk_81
  · exact twinChunk_82
  · exact twinChunk_83
  · exact twinChunk_84
  · exact twinChunk_85
  · exact twinChunk_86
  · exact twinChunk_87
  · exact twinChunk_88
  · exact twinChunk_89
  · exact twinChunk_90
  · exact twinChunk_91
  · exact twinChunk_92
  · exact twinChunk_93
  · exact twinChunk_94
  · exact twinChunk_95
  · exact twinChunk_96
  · exact twinChunk_97
  · exact twinChunk_98
  · exact twinChunk_99

private theorem twinSound {m r : ℕ} (hm : m < 3000) (hr : twinCode m = r + 1) : T m := by
  let k := m / 30
  let i := m % 30
  have hk : k < 100 := by dsimp [k]; omega
  have hi : i ∈ List.range 30 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he : 30 * k + i = m := by dsimp [k, i]; omega
  have hv := List.all_eq_true.mp (twinChunks k hk) i hi
  change checkTwin (30 * k + i) (twinCode m) = true at hv
  rw [he, hr] at hv
  have hc : decide (r ≤ 2 ∧ (9*m+3*r-1).Prime ∧ (9*m+3*r+1).Prime) = true := by
    simpa [checkTwin] using hv
  exact ⟨r, of_decide_eq_true hc⟩

private def valid (n : ℕ) (z : ℤ) (r : ℕ) : Bool :=
  let m := term n z
  decide (pent z ≤ n ∧ z ≠ 0 ∧ m < 3000 ∧ twinCode m = r + 1)

private theorem valid_rep {n : ℕ} {z : ℤ} {r : ℕ} (h : valid n z r = true) :
    P n (term n z) z := by
  let m := term n z
  change decide (pent z ≤ n ∧ z ≠ 0 ∧ m < 3000 ∧ twinCode m = r + 1) = true at h
  obtain ⟨hb, hz, hm, hr⟩ := of_decide_eq_true h
  refine ⟨twinSound hm hr, hz, ?_⟩
  change (m : ℤ) + pent z = n
  dsimp [m, term]
  rw [Int.toNat_of_nonneg (by omega)]
  omega

private def exceptions : Finset ℕ := {1, 54, 84, 87, 109, 174, 252, 344, 1234, 1439, 2924}

private def parameter (code : ℕ) : ℤ := (↑(code / 3) : ℤ) - 50

private def validRow (n row : ℕ) : Bool :=
  let x := row % 512
  let y := row / 512
  valid n (parameter x) (x % 3) &&
    (if n ∈ exceptions then true else
      valid n (parameter y) (y % 3) && decide (parameter x ≠ parameter y))

private theorem rowResult {n row : ℕ} (h : validRow n row = true) :
    0 < a n ∧ (a n = 1 → n ∈ exceptions) := by
  let x := row % 512
  let y := row / 512
  change (valid n (parameter x) (x % 3) &&
    (if n ∈ exceptions then true else
      valid n (parameter y) (y % 3) && decide (parameter x ≠ parameter y))) = true at h
  obtain ⟨hx, hrest⟩ := Bool.and_eq_true_iff.mp h
  have hp := valid_rep hx
  have hf := representationsFinite n
  refine ⟨(Set.ncard_pos hf).mpr ⟨(term n (parameter x), parameter x), hp⟩, fun ha => ?_⟩
  by_contra hn
  rw [if_neg hn] at hrest
  obtain ⟨hy, hne⟩ := Bool.and_eq_true_iff.mp hrest
  have hdistinct : parameter x ≠ parameter y := of_decide_eq_true hne
  have hncard : 1 < a n := (Set.one_lt_ncard hf).mpr
    ⟨(term n (parameter x), parameter x), hp, (term n (parameter y), parameter y), valid_rep hy, fun h => hdistinct (congrArg Prod.snd h)⟩
  omega

private def rows : ℕ → List ℕ
  | 0 => [155, 78997, 78484, 78995, 75934, 76445, 80018, 80529, 81040, 75409, 81042, 79009, 74912, 75423, 82063, 82574, 80013, 82574, 73871, 80543, 81039, 74404, 72355, 81570, 80035, 84108, 72331, 84106, 73867, 83084]
  | 1 => [81039, 81548, 82083, 83082, 72359, 72870, 71333, 70822, 81063, 72841, 85640, 71815, 84616, 83081, 74893, 85129, 71333, 70791, 78479, 82598, 69802, 69289, 83624, 169, 69802, 85129, 87174, 82565, 86148, 69253]
  | 2 => [69766, 69289, 86150, 78988, 69764, 70313, 79530, 84101, 85636, 69293, 86188, 68267, 68780, 70317, 74912, 86701, 67715, 87682, 67713, 83074, 88195, 68267, 68739, 138, 88193, 70317, 132, 68226, 87169, 84139]
  | 3 => [68780, 66736, 67247, 71854, 88239, 88752, 87169, 66736, 86145, 89216, 88191, 66686, 89727, 89216, 72324, 70272, 66223, 90238, 168, 81550, 67199, 89214, 69807, 86702, 67199, 88704, 89779, 90290, 87217, 64690]
  | 4 => [65203, 89214, 89779, 70825, 65201, 65661, 84604, 91259, 90748, 64637, 69759, 91261, 88243, 65659, 69761, 84141, 90748, 91259, 71345, 66734, 88188, 91261, 89779, 75402, 67254, 63157, 63668, 63157, 67766, 66734]
  | 5 => [63670, 68221, 69812, 70793, 91770, 92793, 92280, 64633, 73338, 64181, 93306, 71851, 91768, 86653, 90804, 92793, 92280, 65714, 86145, 92793, 93306, 66685, 68735, 123, 92280, 62137, 61624, 68279, 93368, 62137]
  | 6 => [85626, 89273, 91830, 63159, 91768, 88697, 94327, 93814, 62581, 91254, 94327, 64185, 62583, 86653, 65141, 92855, 63672, 93814, 63605, 85125, 62648, 94838, 61559, 71817, 66223, 62135, 94325, 92790, 90741, 94908]
  | 7 => [93371, 60602, 61115, 94908, 68785, 92860, 63605, 60602, 81025, 66734, 61115, 95348, 62579, 93810, 95859, 96372, 80056, 62068, 73386, 95346, 91835, 74426, 61043, 93810, 60091, 92860, 92275, 60532, 63672, 92858]
  | 8 => [67259, 94834, 92275, 96370, 61557, 65657, 59071, 59582, 94397, 60606, 85695, 114, 59071, 70267, 61117, 96372, 66223, 95422, 93373, 59505, 95856, 97391, 97904, 65649, 67199, 93809, 94397, 97391, 62653, 64114]
  | 9 => [94320, 97391, 59071, 70327, 91760, 96369, 60093, 96446, 67701, 58479, 97904, 60527, 61627, 88701, 97904, 88689, 92354, 59585, 94400, 57025, 57538, 87737, 97986, 93809, 96960, 78985, 61624, 58049, 62656, 60602]
  | 10 => [95854, 98925, 99436, 93805, 96878, 92785, 98414, 57025, 98412, 92862, 63600, 98925, 99436, 64114, 60095, 62061, 98414, 57025, 62648, 58558, 99436, 94829, 57452, 64188, 92354, 57965, 71278, 95345, 66165, 60613]
  | 11 => [55492, 56003, 99524, 94917, 98414, 59589, 94397, 99011, 96878, 94834, 94404, 97475, 62579, 174, 100459, 100970, 56425, 60522, 55403, 99011, 100459, 56003, 99433, 94908, 99524, 100970, 63593, 57025, 93292, 99946]
  | 12 => [100459, 86653, 61631, 56005, 96873, 59498, 56425, 97477, 62574, 92778, 95851, 60525, 91760, 57965, 96873, 54472, 98503, 100038, 54983, 59592, 57540, 99016, 97899, 93894, 61120, 62068, 59079, 100038, 62653, 95422]
  | 13 => [54983, 102504, 53863, 75366, 95847, 101480, 92359, 101480, 71276, 98918, 100551, 57032, 53863, 57958, 97984, 58054, 101991, 54376, 93301, 59592, 97899, 97382, 54887, 102502, 98414, 88682, 56423, 54376, 60012, 59587]
  | 14 => [57540, 102502, 99431, 58054, 100555, 53450, 102089, 100042, 55499, 98920, 99531, 95422, 99529, 70854, 97897, 54474, 53961, 57960, 60103, 52426, 95947, 102501, 52836, 102499, 103012, 103525, 102089, 99941, 67783, 103523]
  | 15 => [100555, 64705, 58980, 58467, 52937, 59594, 83556, 53349, 54987, 58472, 97899, 55907, 104036, 93795, 56423, 54470, 101988, 101477, 90813, 95348, 102091, 99939, 103012, 101062, 60098, 103525, 94414, 99021, 56524, 51917]
  | 16 => [54990, 56934, 103118, 65638, 99532, 59501, 53863, 51917, 102092, 52323, 54987, 102605, 51406, 101062, 100450, 103521, 104544, 105057, 104546, 64099, 99426, 64205, 105568, 83142, 52836, 53345, 104544, 51917, 55403, 51809]
  | 17 => [105570, 99016, 52836, 70317, 105568, 103521, 103008, 101062, 98503, 103521, 100450, 94920, 103118, 63089, 104544, 55905, 66223, 53453, 62562, 97386, 67194, 50897, 50384, 50895, 104656, 53457, 101988, 103633, 55499, 105167]
  | 18 => [104034, 94910, 49360, 101071, 97998, 103521, 98512, 105169, 60014, 53453, 99423, 106078, 106589, 106078, 51295, 53349, 106591, 49873, 54877, 60515, 104034, 106078, 106589, 101064, 89710, 107102, 104543, 105057, 104140, 50897]
  | 19 => [104029, 105054, 62557, 58568, 98508, 54366, 52831, 51921, 60011, 53455, 54877, 99934, 104144, 101475, 49247, 51809, 90720, 98917, 104031, 106196, 105683, 102610, 49363, 101076, 104656, 56020, 53855, 107218, 56413, 51921]
  | 20 => [102099, 48338, 51408, 93805, 106707, 51924, 101988, 53345, 50269, 107612, 108123, 107610, 49243, 48220, 59091, 108636, 52831, 99930, 104543, 105170, 108123, 48218, 49360, 48340, 100443, 53340, 51408, 53460, 66170, 106074]
  | 21 => [50267, 102490, 103012, 57965, 105563, 108636, 60000, 49874, 104034, 51802, 108123, 105054, 54877, 52316, 57552, 107102, 56521, 107612, 98397, 50895, 88279, 52438, 108245, 96470, 105687, 108636, 104663, 108634, 50389, 49871]
  | 22 => [108123, 105174, 108245, 50782, 105567, 59606, 48855, 107098, 59997, 68217, 102101, 109657, 109144, 106071, 106584, 109657, 103127, 47193, 101981, 107607, 46805, 107734, 46680, 57943, 108247, 101473, 48728, 107609, 104151, 51921]
  | 23 => [54990, 99927, 47704, 48215, 52831, 101073, 110168, 51801, 104661, 99930, 97883, 109655, 108120, 101076, 99419, 108633, 61545, 107610, 48853, 107097, 50387, 106078, 103118, 101078, 48858, 48345, 110296, 45785, 110298, 107095]
  | 24 => [55002, 52438, 45272, 47318, 51406, 47321, 49368, 103514, 50271, 44761, 46810, 94930, 49363, 58068, 45272, 108761, 110678, 45653, 48724, 111189, 111702, 48342, 45142, 89190, 110676, 109785, 56416, 108629, 111700, 64712]
  | 25 => [50387, 46165, 111702, 108636, 49363, 92764, 106580, 103509, 47700, 102605, 102106, 44629, 110678, 109655, 48855, 107225, 45140, 47189, 102101, 107607, 46678, 105174, 47832, 101468, 46678, 53342, 52937, 108761, 96981, 105169]
  | 26 => [108250, 48349, 44252, 106203, 43228, 111325, 48855, 43741, 54877, 44763, 54987, 100047, 45276, 109787, 110164, 49873, 110300, 47325, 104031, 44629, 104027, 99035, 44252, 108763, 44115, 111186, 112721, 113234, 110163, 111189]
  | 27 => [47699, 109787, 112721, 96343, 110168, 113234, 102993, 46169, 98411, 113234, 108115, 102610, 103118, 108636, 49233, 47186, 43089, 43741, 111700, 112210, 111699, 46165, 110812, 50782, 43089, 111186, 51288, 105172, 110163, 50907]
  | 28 => [50267, 46294, 110675, 102492, 100572, 108636, 104544, 46301, 48855, 43741, 44115, 44768, 41695, 108766, 112863, 42208, 45272, 43744, 109274, 45790, 47834, 48218, 41695, 58078, 110164, 51804, 110303, 42208, 104546, 46169]
  | 29 => [50259, 112350, 42719, 112350, 103116, 42064, 114255, 114766, 43087, 112208, 47702, 113744, 44255, 48206, 108247, 45792, 110159, 45646, 98517, 49888, 108111, 50768, 46810, 106071, 112721, 42062, 41551, 114766, 104151, 42206]
  | 30 => [44111, 43600, 41695, 50775, 106587, 111182, 110159, 47193, 56519, 113744, 46805, 105054, 46810, 55888, 44255, 51921, 48724, 42208, 50259, 45792, 46675, 43600, 41695, 112206, 114403, 42210, 40673, 113378, 111843, 49871]
  | 31 => [111843, 102487, 41697, 109646, 48726, 45794, 110817, 59589, 109135, 113378, 42723, 113744, 112863, 113744, 43233, 113378, 40673, 105042, 42575, 115789, 116300, 109643, 44108, 109645, 45281, 115789, 51296, 51787, 43235, 44765]
  | 32 => [109132, 112203, 42723, 96468, 114252, 40013, 112719, 114766, 43091, 113739, 116300, 46155, 114401, 108622, 43084, 115789, 103008, 53457, 47834, 113739, 109132, 107607, 42721, 109645, 44113, 48220, 101983, 115789, 43087, 42064]
  | 33 => [104163, 105040, 42723, 113742, 46815, 115789, 43087, 115787, 87157, 49873, 39142, 44773, 42724, 40165, 45286, 103633, 112870, 46155, 48868, 111328, 104034, 41189, 39140, 108763, 98529, 39653, 115430, 40013, 42575, 41186]
  | 34 => [39140, 41189, 39140, 109655, 110676, 111333, 117834, 47177, 104520, 114761, 116810, 113893, 45130, 112208, 117832, 109650, 114255, 115785, 117832, 41035, 116300, 38473, 115274, 108758, 110668, 113378, 117832, 38473, 116808, 51936]
  | 35 => [104034, 117321, 115274, 47184, 56420, 45646, 41544, 108617, 109284, 46302, 116298, 60530, 108108, 39653, 41546, 114765, 115430, 115787, 116454, 43739, 116300, 46309, 52810, 41189, 110152, 49881, 112863, 38473, 104661, 113385]
  | 36 => [111848, 102631, 116456, 40169, 112712, 39657, 96983, 114919, 43235, 115785, 116968, 117479, 116810, 50765, 38120, 117481, 49367, 40009, 43236, 37607, 40680, 100071, 42723, 101598, 115432, 42217, 40519, 39494, 110149, 118342]
  | 37 => [118855, 113744, 116295, 117481, 117829, 114914, 117832, 119366, 36933, 102502, 109142, 37446, 116295, 109648, 110152, 45801, 104517, 118342, 116805, 43595, 104168, 41030, 115271, 44763, 114252, 107086, 117829, 118342, 111843, 41033]
  | 38 => [37959, 109655, 38120, 112357, 36935, 45801, 115430, 37609, 102101, 114914, 42728, 64219, 118855, 58455, 36933, 113378, 41697, 38470, 116454, 97487, 44259, 117484, 38123, 39658, 35563, 117484, 112721, 46316, 111688, 36074]
  | 39 => [38120, 38631, 36587, 41194, 118855, 108636, 115435, 36076, 40678, 112198, 39140, 38634, 44267, 39658, 115274, 39653, 40683, 37612, 116454, 42052, 37955, 119874, 120387, 119364, 49238, 120900, 41541, 35906, 117829, 42220]
  | 40 => [118851, 35906, 109137, 44766, 35395, 39492, 43080, 118508, 40676, 119874, 44099, 37442, 115435, 113741, 37955, 119364, 112870, 114761, 101972, 119874, 36419, 41191, 118855, 119364, 35563, 117481, 96863, 120900, 96851, 111340]
  | 41 => [105690, 112357, 116971, 99, 35563, 115780, 40678, 119362, 43236, 113234, 118851, 43600, 37959, 113897, 39144, 49742, 114415, 34030, 35565, 36078, 36591, 37610, 34543, 50922, 115437, 113220, 117995, 35054, 37101, 118506]
  | 42 => [37955, 109806, 34543, 109787, 118855, 101588, 41709, 36078, 40685, 43744, 118855, 36078, 42735, 44622, 38123, 120897, 121408, 121919, 36928, 33857, 34543, 33857, 38123, 117311, 34543, 47330, 35392, 33855, 43236, 107754]
  | 43 => [37952, 35905, 44271, 41193, 36589, 119359, 112704, 121919, 116454, 44624, 116288, 118337, 41539, 119876, 120557, 34879, 41536, 120898, 48867, 121921, 118851, 117479, 52975, 119361, 35567, 39657, 110817, 34030, 81114, 121070]
  | 44 => [42567, 37441, 36587, 39487, 114250, 120900, 120384, 37609, 42565, 41033, 102116, 35906, 115267, 34879, 39154, 35057, 121584, 122097, 33010, 118508, 36594, 121921, 36592, 119361, 35565, 40177, 33008, 38468, 116288, 121073]
  | 45 => [34546, 105054, 116971, 113732, 34544, 51953, 37104, 40011, 96837, 122097, 122610, 107749, 36591, 106076, 122942, 123453, 32828, 32317, 123966, 119874, 32830, 106071, 123964, 117311, 34541, 120893, 117820, 120900, 116296, 103485]
  | 46 => [123966, 107610, 122608, 113898, 117820, 123453, 120380, 37444, 121408, 33341, 122430, 41025, 122608, 119871, 35388, 120893, 36928, 34033, 116798, 37610, 38130, 44614, 123966, 34879, 36591, 35057, 41697, 122097, 40676, 36076]
  | 47 => [122430, 121921, 118844, 109802, 110659, 115773, 96837, 120895, 36928, 37441, 38979, 33857, 38972, 39492, 122608, 123637, 123124, 31475, 116980, 123637, 42558, 122101, 122942, 33523, 37103, 117309, 33012, 31475, 143, 35905]
  | 48 => [33012, 34037, 44113, 86615, 120559, 35059, 118004, 123635, 116466, 119874, 124148, 38645, 36592, 34881, 121404, 31475, 124987, 115770, 35385, 125498, 32827, 41033, 30779, 33525, 120377, 111181, 43072, 35898, 121401, 57053]
  | 49 => [38130, 125498, 34363, 33523, 117992, 93898, 124985, 31290, 31801, 41030, 123966, 38458, 30779, 32499, 34541, 42045, 40505, 34874, 37108, 113729, 34363, 33525, 123964, 109813, 122427, 49905, 37108, 119359, 124148, 34033]
  | 50 => [32830, 38470, 122427, 40169, 35385, 39653, 32828, 31290, 36926, 112193, 122430, 112193, 109298, 119871, 122937, 119539, 118004, 37619, 87164, 29944, 125175, 112374, 30455, 124664, 36411, 31480, 110817, 29942, 36926, 31290]
  | 51 => [36599, 33526, 116978, 117481, 121591, 32504, 103012, 119532, 67828, 125686, 109303, 125686, 122942, 65779, 30967, 121080, 124985, 121914, 123961, 31478, 124151, 29752, 31799, 127030, 29239, 31288, 121584, 127032, 36928, 123446]
  | 52 => [38983, 118517, 31799, 32310, 44103, 123640, 122935, 126008, 124148, 125498, 30455, 125494, 30263, 33334, 34361, 40013, 32823, 126008, 32830, 121070, 36414, 33846, 126519, 56053, 34361, 127032, 30964, 34040, 47685, 125496]
  | 53 => [125175, 113744, 30455, 47323, 119024, 119357, 120380, 33848, 31801, 29750, 31803, 48203, 30263, 119541, 117829, 32499, 49360, 35054, 121408, 126006, 125175, 120054, 122430, 35061, 126519, 40172, 125179, 28922, 40697, 28922]
  | 54 => [30459, 33338, 28411, 120053, 28409, 39492, 40678, 32506, 31993, 121073, 36591, 122106, 126715, 124664, 120379, 123640, 29433, 126202, 121593, 122101, 116471, 27898, 28411, 34870, 122939, 32497, 28409, 126202, 40512, 27701]
  | 55 => [128564, 33331, 30772, 117301, 30459, 127029, 112884, 124467, 101957, 31477, 32820, 126003, 126715, 124664, 127540, 28725, 41707, 28922, 116288, 27699, 30260, 33843, 30263, 32501, 127540, 31285, 37099, 124664, 36921, 128051]
  | 56 => [126516, 125498, 122619, 127029, 126715, 121075, 104688, 128053, 117817, 125690, 122427, 41026, 122427, 33334, 29239, 28725, 121584, 28723, 109274, 33526, 123956, 107734, 38986, 39487, 30455, 119364, 118009, 128051, 29433, 119864]
  | 57 => [31991, 33530, 28212, 35059, 122617, 28725, 28414, 27389, 124156, 123645, 26878, 33857, 26878, 93941, 46844, 32317, 30964, 126205, 125180, 28922, 31995, 27901, 128766, 33528, 30969, 124664, 28412, 128253, 31996, 28723]
  | 58 => [31796, 26365, 28414, 117313, 127540, 34879, 33020, 26365, 32830, 31288, 130098, 126001, 128560, 127025, 130098, 124664, 30770, 29942, 127536, 27898, 119035, 121905, 130096, 119861, 115452, 27185, 29234, 26365, 102103, 121073]
  | 59 => [26672, 126001, 30768, 32310, 128764, 127025, 28210, 128051, 121586, 126205, 128560, 128049, 28414, 127030, 130098, 28725, 124985, 28925, 31794, 27901, 47680, 125491, 30772, 34869, 121595, 124469, 127538, 45636, 124976, 125496]
  | 60 => [34366, 128049, 30455, 57910, 123131, 42225, 35580, 27389, 129072, 118517, 124980, 27901, 36591, 27185, 26876, 34872, 122930, 29944, 29234, 118529, 126720, 25343, 126720, 25345, 39161, 123649, 30777, 27391, 56550, 26365]
  | 61 => [130304, 33535, 128766, 32499, 129280, 31489, 35568, 27389, 31993, 27903, 24832, 25343, 34352, 117493, 129280, 25345, 30775, 128053, 127536, 28927, 128768, 118330, 128766, 124673, 127535, 31278, 32813, 131630, 129071, 122109]
  | 62 => [130095, 125494, 130093, 27185, 128562, 131630, 25645, 123647, 127536, 125486, 131119, 26161, 122619, 100966, 130093, 124462, 127533, 129791, 35376, 125486, 130095, 26365, 123136, 125493, 28205, 131630, 122930, 26369, 31791, 34038]
  | 63 => [124160, 119866, 131119, 127025, 130098, 124664, 129074, 28725, 121588, 125690, 30255, 26365, 30253, 127030, 127742, 27182, 115257, 124669, 116274, 26367, 30464, 25343, 28205, 27701, 25856, 123441, 30964, 130606, 35385, 34042]
  | 64 => [31791, 117302, 30767, 40179, 28412, 23812, 127747, 23810, 25859, 29956, 130096, 38660, 130304, 131842, 120559, 25345, 28419, 130818, 129074, 113225, 131331, 25348, 122610, 127030, 26669, 23810, 23299, 130818, 129074, 128046]
  | 65 => [130307, 33540, 130093, 39658, 126716, 131842, 33027, 58099, 29232, 26372, 123956, 130604, 131115, 133162, 25643, 131628, 30770, 23596, 129071, 28714, 116271, 29956, 23083, 132138, 38125, 25134, 132651, 131628, 40697, 27699]
  | 66 => [130304, 25130, 23083, 132138, 25856, 48217, 25643, 28716, 24835, 126202, 128559, 133162, 128555, 127236, 41697, 27180, 23299, 131630, 24323, 130604, 128559, 128051, 30768, 34879, 129280, 32312, 124978, 131628, 29433, 128042]
  | 67 => [24832, 26365, 24107, 113718, 130098, 23810, 30979, 131842, 32815, 23594, 36611, 126006, 28212, 27394, 127531, 28725, 33020, 130604, 111680, 125484, 38130, 44773, 24107, 25345, 22279, 131846, 125189, 29958, 132871, 23812]
  | 68 => [128775, 130820, 24325, 127234, 26880, 23814, 132869, 32307, 32818, 129798, 131335, 130602, 24107, 132138, 36613, 131846, 22277, 26367, 121401, 21766, 24839, 25348, 130093, 119539, 30469, 115974, 28409, 131842, 132871, 29956]
  | 69 => [128559, 133161, 134696, 27175, 22056, 22569, 32813, 22569, 127740, 21543, 24839, 113744, 133672, 133159, 128564, 23814, 132648, 128041, 123951, 133162, 24323, 33319, 133672, 27175, 30777, 117301, 25640, 134185, 47865, 27699]
  | 70 => [130311, 129575, 134696, 133162, 30763, 134185, 29229, 22790, 29436, 129577, 24323, 129585, 116784, 125700, 131117, 32317, 25859, 131625, 127535, 22567, 24832, 126202, 22056, 25348, 25861, 22790, 22277, 31480, 54988, 134183]
  | 71 => [126720, 128051, 128773, 47362, 25640, 123441, 121404, 23593, 111688, 22569, 26878, 133162, 23080, 119857, 129064, 127025, 22282, 134409, 134920, 22793, 134922, 26365, 133898, 124470, 26888, 23814, 29443, 132361, 24840, 133164]
  | 72 => [122622, 20233, 20746, 132135, 26669, 131630, 20744, 122121, 25864, 21543, 130311, 130825, 128778, 27396, 130098, 39980, 133896, 134409, 24839, 125494, 134922, 130820, 128564, 125482, 136230, 21029, 22052, 21029, 124966, 133159]
  | 73 => [130086, 118342, 136228, 131626, 25864, 134181, 25636, 22793, 129287, 20005, 24102, 27699, 31995, 27905, 135204, 27173, 23076, 129577, 25859, 135717, 30246, 33535, 134922, 21543, 136228, 21029, 36909, 21257, 25638, 134409]
  | 74 => [24323, 25130, 134694, 25348, 25645, 22790, 125187, 130606, 24323, 128041, 24102, 120061, 20516, 109633, 46808, 21029, 20744, 131849, 24328, 28718, 34558, 25353, 133668, 56065, 22280, 53481, 121389, 23589, 24839, 21545]
  | 75 => [134694, 26151, 23078, 125493, 127744, 132133, 133672, 27173, 111875, 21257, 26890, 37645, 136460, 131851, 135436, 134413, 25861, 135949, 129287, 21259, 126727, 133162, 133900, 131851, 135204, 27173, 18700, 132365, 31791, 20005]
  | 76 => [97878, 130827, 18700, 25355, 121403, 31273, 133900, 21261, 29448, 23817, 134922, 21771, 136460, 131623, 22277, 132365, 29224, 129573, 134694, 133389, 19491, 133154, 18465, 20002, 136227, 21029, 25635, 135949, 24097, 20235]
  | 77 => [132874, 135714, 137249, 32298, 122935, 124450, 23075, 132358, 129283, 21259, 19489, 130594, 133665, 21543, 136460, 23586, 18467, 19213, 24102, 134413, 19489, 135714, 134924, 127234, 137251, 134185, 25645, 134409, 124963, 125498]
  | 78 => [38120, 36078, 130086, 131844, 133898, 134181, 22051, 35064, 19489, 133157, 38976, 136738, 23308, 21771, 20744, 32309, 22284, 124664, 25633, 20235, 132874, 25348, 136230, 25122, 133668, 28725, 20515, 130822, 135203, 21029]
  | 79 => [128559, 135714, 20518, 125474, 20748, 19213, 120370, 135949, 24328, 136976, 136463, 20238, 137487, 133392, 39176, 22800, 23301, 132366, 127536, 21771, 17167, 17678, 18465, 27396, 136463, 17680, 22277, 22797, 19489, 133390]
  | 80 => [19727, 20238, 23306, 25355, 137487, 138000, 135204, 134413, 127751, 19214, 136463, 29738, 130093, 17680, 30243, 22565, 18467, 21264, 19489, 137760, 19487, 17438, 137247, 20000, 118851, 139296, 133900, 138270, 127521, 134409]
  | 81 => [138783, 21534, 20518, 127015, 135199, 22560, 18467, 21262, 29234, 137758, 19487, 136734, 17167, 21538, 17951, 139296, 137251, 135952, 127526, 137758, 138783, 125686, 137487, 109600, 119035, 127017, 20744, 135712, 134691, 21773]
  | 82 => [30462, 26146, 24325, 21543, 20515, 17440, 22056, 18974, 116454, 136974, 138783, 130830, 131108, 124674, 130319, 123661, 22280, 138270, 134691, 135717, 134689, 26372, 19487, 132363, 112901, 17440, 121612, 18976, 134691, 129577]
  | 83 => [24607, 133154, 138783, 136976, 22052, 138000, 123141, 137998, 135203, 20235, 139027, 25362, 134929, 25362, 133907, 124678, 20755, 135950, 17169, 137758, 124959, 15634, 136465, 21771, 17951, 139538, 18195, 137758, 67692, 21769]
  | 84 => [136465, 138514, 139025, 25360, 122932, 139538, 29459, 132140, 125180, 133161, 19729, 17682, 16927, 20000, 18195, 23584, 18467, 139294, 17171, 21257, 138783, 135709, 20508, 139291, 138780, 18973, 18707, 15389, 18193, 136731]
  | 85 => [134694, 133394, 16924, 19995, 135204, 28704, 17948, 139293, 19729, 137998, 19489, 15387, 15900, 140315, 18191, 22560, 140828, 139293, 19731, 20005, 136463, 140315, 137244, 20242, 22280, 132125, 20516, 139296, 25859, 18973]
  | 86 => [108063, 26377, 136228, 17440, 23071, 120885, 133672, 138269, 25633, 21531, 136465, 136978, 139804, 25360, 23308, 139538, 127752, 23584, 18193, 15387, 134922, 17678, 28198, 20002, 15900, 31278, 129283, 16413, 135206, 37405]
  | 87 => [138783, 17678, 18460, 139538, 140828, 134416, 135443, 138272, 29457, 135717, 136230, 133394, 126732, 20235, 34582, 132373, 23316, 15637, 140054, 129575, 17174, 138267, 14612, 16411, 18700, 16661, 14612, 135949, 134694, 14101]
  | 88 => [24854, 133150, 19729, 139538, 141076, 138005, 141076, 131846, 25864, 22805, 16150, 135710, 19489, 136736, 14612, 15125, 110348, 15389, 141078, 136731, 126727, 17682, 14614, 27697, 25875, 132370, 17946, 16409, 132632, 13849]
  | 89 => [142362, 25118, 141338, 20002, 138776, 16661, 132643, 14873, 140824, 137758, 139025, 130585, 141338, 16411, 17948, 140317, 18456, 141849, 140824, 136974, 139030, 140313, 142362, 39970, 23304, 17685, 137240, 141849, 17171, 18973]
  | 90 => [19482, 128042, 15900, 117482, 135194, 137757, 117788, 137758, 17169, 20238, 33031, 128267, 138778, 34870, 141336, 138005, 141076, 16409, 43043, 15125, 130079, 19995, 140052, 20235, 17944, 139538, 132636, 124681, 127521, 14873]
  | 91 => [134687, 138514, 14362, 131626, 140826, 137762, 18195, 141849, 140054, 14873, 139030, 133390, 18708, 33547, 23075, 139541, 25635, 129577, 135443, 15387, 19489, 130841, 141592, 139543, 18200, 15129, 140824, 13081, 17944, 136983]
  | 92 => [140054, 26137, 17176, 14103, 140824, 18976, 141592, 142105, 18198, 122097, 17174, 15639, 14616, 14103, 18191, 22557, 137496, 15129, 127751, 13849, 15898, 15639, 13592, 113938, 135192, 142105, 23076, 138265, 140054, 142105]
  | 93 => [26671, 129570, 19487, 16411, 12311, 140310, 135189, 143894, 140823, 135959, 132631, 140315, 143381, 16658, 16148, 14870, 133653, 134414, 132632, 142870, 13335, 15634, 142362, 120075, 143381, 141846, 17941, 15641, 116980, 143894]
  | 94 => [131095, 109814, 142616, 21776, 143381, 139286, 127749, 15385, 129047, 138267, 139802, 129561, 141335, 139538, 136228, 25350, 18460, 139296, 132886, 133149, 142359, 138519, 143381, 16663, 14362, 131606, 12568, 139294, 134689, 142103]
  | 95 => [134927, 13849, 14357, 25360, 15898, 16661, 18196, 12822, 17174, 26156, 142359, 138514, 141335, 136736, 13592, 143894, 18195, 143894, 109106, 15639, 139025, 25115, 142616, 16658, 14360, 45612, 141076, 138272, 124156, 26391]
  | 96 => [142362, 15644, 13595, 20250, 11035, 11548, 17941, 144156, 142360, 11546, 19487, 25113, 11035, 143130, 139032, 140569, 133915, 144156, 139800, 135947, 19482, 15642, 13595, 14106, 17944, 23810, 129307, 11548, 139799, 135961]
  | 97 => [15895, 14106, 11035, 136738, 14362, 11548, 22296, 15389, 140824, 142108, 126512, 133150, 13333, 212, 16147, 141844, 12307, 145426, 139795, 144404, 13335, 142868, 134939, 13842, 14612, 140565, 10771, 11282, 16919, 144154]
  | 98 => [11795, 21524, 137496, 21536, 141083, 139282, 140819, 145426, 125191, 144156, 139795, 15380, 12059, 125474, 12571, 11282, 18451, 138005, 140823, 11284, 136463, 136729, 136465, 132116, 126490, 15129, 23301, 13081, 50451, 13849]
  | 99 => [140054, 144404, 12059, 144402, 140821, 23584, 144915, 14873, 25864, 11546, 24623, 17678, 143383, 142866, 20746, 143894, 135444, 15129, 17939, 136983, 139030, 13844, 138775, 44564, 141595, 15132, 12307, 142108, 142355, 144154]
  | _ => []

private def checkedBlock (k : ℕ) : Bool :=
  (List.range 30).all fun i => validRow (30 * k + 1 + i) ((rows k).getD i 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_0 : checkedBlock 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_1 : checkedBlock 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_2 : checkedBlock 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_3 : checkedBlock 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_4 : checkedBlock 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_5 : checkedBlock 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_6 : checkedBlock 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_7 : checkedBlock 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_8 : checkedBlock 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_9 : checkedBlock 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_10 : checkedBlock 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_11 : checkedBlock 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_12 : checkedBlock 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_13 : checkedBlock 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_14 : checkedBlock 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_15 : checkedBlock 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_16 : checkedBlock 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_17 : checkedBlock 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_18 : checkedBlock 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_19 : checkedBlock 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_20 : checkedBlock 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_21 : checkedBlock 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_22 : checkedBlock 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_23 : checkedBlock 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_24 : checkedBlock 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_25 : checkedBlock 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_26 : checkedBlock 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_27 : checkedBlock 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_28 : checkedBlock 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_29 : checkedBlock 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_30 : checkedBlock 30 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_31 : checkedBlock 31 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_32 : checkedBlock 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_33 : checkedBlock 33 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_34 : checkedBlock 34 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_35 : checkedBlock 35 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_36 : checkedBlock 36 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_37 : checkedBlock 37 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_38 : checkedBlock 38 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_39 : checkedBlock 39 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_40 : checkedBlock 40 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_41 : checkedBlock 41 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_42 : checkedBlock 42 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_43 : checkedBlock 43 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_44 : checkedBlock 44 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_45 : checkedBlock 45 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_46 : checkedBlock 46 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_47 : checkedBlock 47 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_48 : checkedBlock 48 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_49 : checkedBlock 49 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_50 : checkedBlock 50 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_51 : checkedBlock 51 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_52 : checkedBlock 52 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_53 : checkedBlock 53 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_54 : checkedBlock 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_55 : checkedBlock 55 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_56 : checkedBlock 56 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_57 : checkedBlock 57 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_58 : checkedBlock 58 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_59 : checkedBlock 59 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_60 : checkedBlock 60 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_61 : checkedBlock 61 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_62 : checkedBlock 62 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_63 : checkedBlock 63 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_64 : checkedBlock 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_65 : checkedBlock 65 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_66 : checkedBlock 66 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_67 : checkedBlock 67 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_68 : checkedBlock 68 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_69 : checkedBlock 69 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_70 : checkedBlock 70 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_71 : checkedBlock 71 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_72 : checkedBlock 72 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_73 : checkedBlock 73 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_74 : checkedBlock 74 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_75 : checkedBlock 75 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_76 : checkedBlock 76 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_77 : checkedBlock 77 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_78 : checkedBlock 78 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_79 : checkedBlock 79 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_80 : checkedBlock 80 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_81 : checkedBlock 81 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_82 : checkedBlock 82 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_83 : checkedBlock 83 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_84 : checkedBlock 84 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_85 : checkedBlock 85 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_86 : checkedBlock 86 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_87 : checkedBlock 87 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_88 : checkedBlock 88 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_89 : checkedBlock 89 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_90 : checkedBlock 90 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_91 : checkedBlock 91 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_92 : checkedBlock 92 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_93 : checkedBlock 93 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_94 : checkedBlock 94 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_95 : checkedBlock 95 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_96 : checkedBlock 96 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_97 : checkedBlock 97 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_98 : checkedBlock 98 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem chunk_99 : checkedBlock 99 = true := by decide +kernel

private theorem blocks (k : ℕ) (hk : k < 100) : checkedBlock k = true := by
  interval_cases k
  · exact chunk_0
  · exact chunk_1
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28
  · exact chunk_29
  · exact chunk_30
  · exact chunk_31
  · exact chunk_32
  · exact chunk_33
  · exact chunk_34
  · exact chunk_35
  · exact chunk_36
  · exact chunk_37
  · exact chunk_38
  · exact chunk_39
  · exact chunk_40
  · exact chunk_41
  · exact chunk_42
  · exact chunk_43
  · exact chunk_44
  · exact chunk_45
  · exact chunk_46
  · exact chunk_47
  · exact chunk_48
  · exact chunk_49
  · exact chunk_50
  · exact chunk_51
  · exact chunk_52
  · exact chunk_53
  · exact chunk_54
  · exact chunk_55
  · exact chunk_56
  · exact chunk_57
  · exact chunk_58
  · exact chunk_59
  · exact chunk_60
  · exact chunk_61
  · exact chunk_62
  · exact chunk_63
  · exact chunk_64
  · exact chunk_65
  · exact chunk_66
  · exact chunk_67
  · exact chunk_68
  · exact chunk_69
  · exact chunk_70
  · exact chunk_71
  · exact chunk_72
  · exact chunk_73
  · exact chunk_74
  · exact chunk_75
  · exact chunk_76
  · exact chunk_77
  · exact chunk_78
  · exact chunk_79
  · exact chunk_80
  · exact chunk_81
  · exact chunk_82
  · exact chunk_83
  · exact chunk_84
  · exact chunk_85
  · exact chunk_86
  · exact chunk_87
  · exact chunk_88
  · exact chunk_89
  · exact chunk_90
  · exact chunk_91
  · exact chunk_92
  · exact chunk_93
  · exact chunk_94
  · exact chunk_95
  · exact chunk_96
  · exact chunk_97
  · exact chunk_98
  · exact chunk_99

theorem OMA.solution : OMA.R_oeis_a257497_R1.H1 := by
  intro n hn hb
  let k := (n - 1) / 30
  let i := (n - 1) % 30
  have hk : k < 100 := by dsimp [k]; omega
  have hi : i ∈ List.range 30 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he : 30 * k + 1 + i = n := by dsimp [k, i]; omega
  have hv := List.all_eq_true.mp (blocks k hk) i hi
  change validRow (30 * k + 1 + i) ((rows k).getD i 0) = true at hv
  rw [he] at hv
  obtain ⟨hp, hs⟩ := rowResult hv
  exact ⟨fun _ => hp, hs⟩
