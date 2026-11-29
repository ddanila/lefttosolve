import OMAStatements.S_oeis_a389392
import Mathlib.Tactic

open OMA.S_oeis_a389392

namespace A389392

/-- A tile covering the origin face has an acute vertex at the origin,
with its long base on one of the two incident board sides. -/
theorem origin_face_placement {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (1, 1)) :
    (turn = 0 ∧ shift = (0, 0)) ∨ (turn = 4 ∧ shift = (0, (b : ℤ))) := by
  obtain ⟨x, y⟩ := shift
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hb' : (s : ℤ) < b := by exact_mod_cast hb
  have hlong : (0 : ℤ) < b := hs'.trans hb'
  have hshort : 0 < (b : ℤ) - s := sub_pos.mpr hb'
  have next₀ : (0 : Fin 4) + 1 = 1 := rfl
  have next₁ : (1 : Fin 4) + 1 = 2 := rfl
  have next₂ : (2 : Fin 4) + 1 = 3 := rfl
  have next₃ : (3 : Fin 4) + 1 = 0 := rfl
  have corner₀ : corners (b, s) 0 = (0, 0) := rfl
  have corner₁ : corners (b, s) 1 = ((b : ℤ), 0) := rfl
  have corner₂ : corners (b, s) 2 = ((b : ℤ) - s, (s : ℤ)) := rfl
  have corner₃ : corners (b, s) 3 = (0, (s : ℤ)) := rfl
  unfold covers at hc
  have c₀ := hc 0
  have c₁ := hc 1
  have c₂ := hc 2
  have c₃ := hc 3
  clear hc
  simp only [next₀, next₁, next₂, next₃, corner₀, corner₁, corner₂, corner₃] at c₀ c₁ c₂ c₃
  have i₀ := hi 0
  have i₁ := hi 1
  have i₂ := hi 2
  have i₃ := hi 3
  clear hi
  simp only [corner₀, corner₁, corner₂, corner₃] at i₀ i₁ i₂ i₃
  fin_cases turn <;>
    norm_num [place, rotate, inBoard, leftOf, Function.iterate_succ_apply']
      at c₀ c₁ c₂ c₃ i₀ i₁ i₂ i₃
  · have hx : 3 * x ≤ 1 := by nlinarith only [c₃, hs']
    have hy : 3 * y ≤ 1 := by nlinarith only [c₀, hlong]
    exact Or.inl ⟨by decide, Prod.ext (by omega) (by omega)⟩
  · have hsum : 3 * (x + y) ≤ 2 := by nlinarith only [c₃, hs']
    omega
  · have hsum : 3 * (x + y - s) ≤ 2 := by nlinarith only [c₂, hshort]
    omega
  · have hsum : 3 * (x + y - b) ≤ 2 := by nlinarith only [c₁, hs']
    omega
  · have hx : 3 * x ≤ 1 := by nlinarith only [c₀, hlong]
    have hy : 3 * (y - b) ≤ 1 := by nlinarith only [c₁, hs']
    exact Or.inr ⟨by decide, Prod.ext (by omega) (by omega)⟩
  · have hsum : 3 * (x + y) ≤ 2 := by nlinarith only [c₀, hlong]
    omega

end A389392
