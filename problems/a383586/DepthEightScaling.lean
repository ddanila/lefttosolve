namespace OMA.S_oeis_a383586

theorem depthEightFinite_of_base {cutoff : ℕ}
    (base : ∀ n : ℕ, 2876 < n → n ≤ cutoff →
      (¬ ∃ k q : ℕ, 2 ≤ k ∧ 2876 < q ∧ k * q = n) → ¬ diameterAtMost n 8)
    (n : ℕ) (lo : 2876 < n) (hi : n ≤ cutoff) : ¬ diameterAtMost n 8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases scaled : ∃ k q : ℕ, 2 ≤ k ∧ 2876 < q ∧ k * q = n
    · obtain ⟨k, q, hk, hq, rfl⟩ := scaled
      have smaller : q < k * q := by
        have := Nat.mul_le_mul_right q hk
        omega
      exact not_diameterAtMost_scale q 8 k (by omega) (ih q smaller hq (by omega))
    · exact base n lo hi scaled

end OMA.S_oeis_a383586
