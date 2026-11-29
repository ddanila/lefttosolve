import OMAStatements.S_oeis_a401001

namespace A401001

/-- The reported largest exception satisfies the full exception predicate. -/
theorem exception_1650 :
    ∀ b : ℕ, 2 ≤ b → b ^ 2 ≤ 1650 → ¬ (Nat.digits b 1650).sum.Prime := by
  intro b hb hsq
  have h40 : b ≤ 40 := by
    by_contra! h
    have hbig := Nat.pow_le_pow_left (show 41 ≤ b by omega) 2
    norm_num at hbig
    omega
  interval_cases b <;> decide

/-- Three-digit inputs with a prime sum have an admissible witness base. -/
theorem three_digit_witness (b u v w : ℕ) (hb : 2 ≤ b) (hu : 0 < u)
    (hub : u < b) (hvb : v < b) (hwb : w < b)
    (hp : Nat.Prime (u + v + w)) :
    b ^ 2 ≤ u * b ^ 2 + v * b + w ∧
      (Nat.digits b (u * b ^ 2 + v * b + w)).sum.Prime := by
  constructor
  · have := Nat.mul_le_mul_right (b ^ 2) (show 1 ≤ u by omega)
    omega
  · have hd : Nat.ofDigits b [w, v, u] = u * b ^ 2 + v * b + w := by
      simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero]
      ring
    rw [← hd, Nat.digits_ofDigits b (by omega)]
    · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp
    · intro l hl
      simp at hl
      rcases hl with rfl | rfl | rfl <;> assumption
    · intro _
      simpa using hu.ne'

end A401001
