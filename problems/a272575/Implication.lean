import OMAReductions.R_oeis_a272575_R1

/-! Compare A272575 R1 with Luca and Patel, Theorem 1. The input below is
    the nonnegative-index restriction of the cited external theorem. -/

namespace FibonacciPowerComparison

open OMA.R_oeis_a272575_R1 OMA.S_oeis_a272575

def LucaPatel : Prop := ∀ i j a b : ℕ, i % 2 = j % 2 → 2 ≤ b →
  ((a : ℤ) ^ b = (Nat.fib i : ℤ) + Nat.fib j ∨
   (a : ℤ) ^ b = (Nat.fib i : ℤ) - Nat.fib j) →
  max i j ≤ 36 ∨ (a = 0 ∧ i = j)

theorem same (lp : LucaPatel) : H1 := by
  intro i j a b hp hb hpos he
  rcases lp i j a b hp hb (.inl (by exact_mod_cast he)) with h | ⟨rfl, _⟩
  · exact max_le_iff.mp h
  · rw [zero_pow (by omega)] at he
    omega

theorem reverse : (type_of% @OMA.S_oeis_a272575.main) → H3 := by
  intro root i j a b _ hi _ hb he
  have hp := Nat.fib_pos.mpr hi
  have mem : Nat.fib i + Nat.fib j ∈
      {m : ℕ | IsPerfectPower m ∧ ∃ x y : ℕ, Nat.fib x + Nat.fib y = m} :=
    ⟨⟨by omega, a, b, hb, he⟩, i, j, rfl⟩
  rw [root] at mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at mem
  have upper : Nat.fib i + Nat.fib j ≤ 14930496 := by omega
  have lower : Nat.fib 37 = 24157817 := by norm_num
  constructor
  · by_contra! h
    have := Nat.fib_mono (show 37 ≤ i by omega)
    omega
  · by_contra! h
    have := Nat.fib_mono (show 37 ≤ j by omega)
    omega

/-- The minus sign also bounds a single term. R1's checked finite range
    then rules out the indices from 13 to 35. -/
theorem singleFromDifference (lp : LucaPatel) : H2 := by
  intro i a b hb hpos he
  cases i with
  | zero => simp at hpos
  | succ n =>
    have diff : (a : ℤ) ^ b = (Nat.fib (n+2) : ℤ) - Nat.fib n := by
      rw [Nat.fib_add_two, Nat.cast_add, ← he]
      push_cast
      ring
    rcases lp (n+2) n a b (by omega) hb (.inr diff) with h | ⟨_, h⟩
    · have h35 : n + 1 ≤ 35 := by omega
      have pow : IsPerfectPower (Nat.fib 0 + Nat.fib (n+1)) := by
        simpa using (show IsPerfectPower (Nat.fib (n+1)) from ⟨hpos, a, b, hb, he⟩)
      have lst := OMA.R_oeis_a272575_R1.fin 0 (n+1) (by omega) (by omega) pow
      simp only [Nat.fib_zero, zero_add] at lst
      by_contra! h13
      have lo := Nat.fib_mono (show 13 ≤ n + 1 by omega)
      have hi := Nat.fib_mono h35
      norm_num at lo hi
      by_cases h16 : n + 1 ≤ 16
      · have u := Nat.fib_mono h16
        norm_num at u
        omega
      by_cases h18 : 18 ≤ n + 1
      · have l := Nat.fib_mono h18
        norm_num at l
        omega
      rw [show n + 1 = 17 by omega] at lst
      norm_num at lst
    · omega

theorem remaining (lp : LucaPatel) :
    (type_of% @OMA.S_oeis_a272575.main) ↔ H3 :=
  ⟨reverse, OMA.R_oeis_a272575_R1.main (same lp) (singleFromDifference lp)⟩

#print axioms same
#print axioms reverse
#print axioms singleFromDifference
#print axioms remaining

end FibonacciPowerComparison
