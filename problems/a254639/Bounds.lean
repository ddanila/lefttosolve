import OMAStatements.S_oeis_a254639

namespace OMA.S_oeis_a254639

private theorem indices_le_sqrt (m x y z : ℕ)
    (h : x * (x + 1) / 2 + y * (3 * y + 2) + z * (3 * z - 2) = m) :
    x ≤ Nat.sqrt (2 * m) ∧ y ≤ Nat.sqrt m ∧ z ≤ Nat.sqrt m := by
  have hx : x * (x + 1) / 2 ≤ m := by omega
  have hy : y * (3 * y + 2) ≤ m := by omega
  have hz : z * (3 * z - 2) ≤ m := by omega
  constructor
  · apply Nat.le_sqrt.mpr
    have hdiv : 2 * (x * (x + 1) / 2) + x * (x + 1) % 2 = x * (x + 1) :=
      Nat.div_add_mod _ _
    by_cases h0 : x = 0
    · simp [h0]
    · have hpos : 1 ≤ x := by omega
      have hrem : x * (x + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
      nlinarith
  constructor
  · apply Nat.le_sqrt.mpr
    nlinarith
  · apply Nat.le_sqrt.mpr
    by_cases h0 : z = 0
    · simp [h0]
    · have hv : z ≤ 3 * z - 2 := by omega
      exact (Nat.mul_le_mul_left z hv).trans hz

/-- Truncate the exact statement's ranges using the quadratic summands. -/
theorem r_eq_bounded (m : ℕ) :
    r m =
      ((Finset.range (min m (Nat.sqrt (2 * m)) + 1) ×ˢ
        Finset.range (min m (Nat.sqrt m) + 1) ×ˢ
        Finset.range (min m (Nat.sqrt m) + 1)).filter
        (fun p => p.1 * (p.1 + 1) / 2 +
          p.2.1 * (3 * p.2.1 + 2) + p.2.2 * (3 * p.2.2 - 2) = m)).card := by
  unfold r
  congr 1
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, h⟩
    obtain ⟨hx', hy', hz'⟩ := indices_le_sqrt m x y z h
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩
  · rintro ⟨⟨hx, hy, hz⟩, h⟩
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩

end OMA.S_oeis_a254639
