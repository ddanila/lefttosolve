import Classification

namespace A378421Proof

open OMA.S_oeis_a378421

/-- The least base representative for an odd output in the residue table. -/
def oddFirst : Finset (ℕ × ℤ) :=
  {(101, 9), (301, 7139), (701, 3179), (901, 19), (3001, 1397),
   (7001, 1793), (9001, 91), (30001, 3971), (70001, 7931),
   (300001, 9713), (700001, 9317)}

private theorem residue_table :
    ∀ (a : Fin 4) (m : Fin 10), m.val % 2 = 1 → m.val % 5 ≠ 0 →
      ∃ p ∈ oddFirst,
        p.2 = oddOutput m.val ((a.val + 3) % 4) ∧
        p.1 ≤ 1 + 10 ^ ((a.val + 2) % 4 + 2) * m.val := by
  decide +kernel

theorem equalValuation_lower {n : ℕ} {x : ℤ} (h : EqualValuationOutput n x) :
    ∃ p ∈ oddFirst, p.2 = x ∧ p.1 ≤ n := by
  rcases h with ⟨a, m, ha, hm2, hm5, hn, hx⟩
  let a4 : Fin 4 := ⟨a % 4, Nat.mod_lt a (by decide)⟩
  let m10 : Fin 10 := ⟨m % 10, Nat.mod_lt m (by decide)⟩
  obtain ⟨p, hp, hpval, hpbase⟩ := residue_table a4 m10 (by dsimp [m10]; omega)
    (by dsimp [m10]; omega)
  refine ⟨p, hp, ?_, ?_⟩
  · rw [hx, hpval]
    have h : ((a4.val + 3) % 4) = (a + 3) % 4 := by dsimp [a4]; omega
    rw [h]
  · have hsmall : (a4.val + 2) % 4 + 2 ≤ a := by dsimp [a4]; omega
    have hpow : 10 ^ ((a4.val + 2) % 4 + 2) ≤ 10 ^ a :=
      Nat.pow_le_pow_right (by decide) hsmall
    exact hpbase.trans (hn ▸ Nat.add_le_add_left (Nat.mul_le_mul hpow (Nat.mod_le _ _)) 1)

end A378421Proof
