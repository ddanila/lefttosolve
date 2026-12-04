import Mathlib

namespace MO495690

abbrev F := ZMod 197

private instance : Fact (Nat.Prime 197) := ⟨by norm_num⟩

def α : F := 104

theorem alpha_pow_seven : α^7 = 1 := by decide

theorem alpha_four_ne_five : α^4 ≠ α^5 := by decide

/-- Equal brackets obstruct a seventh root of the order-seven diagonal action. -/
theorem no_diagonal_root (r₁ r₂ r₃ r₄ r₅ r₆ : F)
    (hn₁ : r₁ ≠ 0) (hn₂ : r₂ ≠ 0) (hn₃ : r₃ ≠ 0) (hn₆ : r₆ ≠ 0)
    (h₁ : r₁*r₂ = r₄*r₆) (h₂ : r₁*r₃ = r₅*r₆)
    (h₃ : r₁*r₄ = r₂*r₃) (h₄ : r₁*r₅ = r₂*r₄)
    (h₅ : r₂*r₆ = r₃*r₅)
    (hfour : r₄^7 = α^4) (hfive : r₅^7 = α^5) : False := by
  let k := r₁^5 * r₂^4 * r₃^3 * r₆^3
  have hk : k ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn₁)
      (pow_ne_zero _ hn₂)) (pow_ne_zero _ hn₃)) (pow_ne_zero _ hn₆)
  have he : k*r₄^7 = k*r₅^7 := calc
    _ = (r₄*r₆)^2 * (r₁*r₃)^3 * (r₁*r₄)^2 * (r₂*r₄)^3 * (r₂*r₆) := by
      dsimp [k]
      ring
    _ = (r₁*r₂)^2 * (r₅*r₆)^3 * (r₂*r₃)^2 * (r₁*r₅)^3 * (r₃*r₅) := by
      rw [← h₁, h₂, h₃, ← h₄, h₅]
    _ = _ := by dsimp [k]; ring
  exact alpha_four_ne_five (hfour ▸ hfive ▸ mul_left_cancel₀ hk he)

end MO495690
