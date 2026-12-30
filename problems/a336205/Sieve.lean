import Mathlib

/-!
A336205. A certificate for the cubic congruence and the integer square test.
The unbounded existential statement and the finite enumeration are separate.
-/
namespace A336205

def F (x : ℤ) := x^2 * (x-1)
def C (n z : ℤ) := 27 * (n - F z) + 4

theorem congruence (n x y z : ℤ) (h : F x + F y + F z = n) :
    (3*(x+y)-2) ∣ C n z := by
  refine ⟨9*(x+y)^2 - 3*(x+y) - 2 - 27*x*y, ?_⟩
  rw [← h]
  unfold C F
  ring

theorem difference (x y : ℤ) :
    4 * (F x + F y) =
      (3*(x+y)-2) * (x-y)^2 + (x+y)^2 * (x+y-2) := by
  unfold F
  ring

/-- Recover both integers by halving after testing parity. -/
theorem square_iff (n z k : ℤ) :
    (∃ x y : ℤ, x + y = k ∧ F x + F y + F z = n) ↔
    (∃ d : ℤ, 0 ≤ d ∧ 2 ∣ (k + d) ∧
      4 * (n - F z) - k^2*(k-2) = (3*k-2)*d^2) := by
  constructor
  · rintro ⟨x, y, rfl, rfl⟩
    refine ⟨|x-y|, abs_nonneg _, ?_, ?_⟩
    · rcases le_total 0 (x-y) with h | h
      · rw [abs_of_nonneg h]
        exact ⟨x, by ring⟩
      · rw [abs_of_nonpos h]
        exact ⟨y, by ring⟩
    · rw [sq_abs, add_sub_cancel_right, difference]
      ring
  · rintro ⟨d, _, ⟨x, hx⟩, h⟩
    refine ⟨x, k-x, by omega, ?_⟩
    have H := difference x (k-x)
    rw [show x + (k-x) = k by omega, show x - (k-x) = d by omega] at H
    linarith only [h, H]

theorem displacement (n z k : ℤ) :
    27 * (4*(n-F z) - k^2*(k-2)) =
      4 * C n z + (3*k-2)*(12-(3*k-2)^2) := by
  unfold C
  ring

/-- Four successive arguments of the numerator for z, z-t, z-2t and z-3t. -/
def numerator (n k z : ℤ) := 4 * (n - F z) - k^2 * (k-2)

theorem progression (n k z t i : ℤ) :
    numerator n k (z - i*t) = numerator n k z +
      4*t*i * (3*z^2 - 2*z - (3*z-1)*i*t + i^2*t^2) := by
  unfold numerator F
  ring

/-- Upper endpoint for the least-coordinate band. -/
theorem band (h m b : ℤ)
    (lo : 1000000000 ≤ h) (hi : h ≤ 1282440699)
    (hb : 3*h-1 ≤ b) (hm : 0 ≤ m)
    (rel : m * (3*b^2 + 3*m*b + m^2 - 3) ≤ 27*h^2*(h+1) + 192514) :
    m < 1000000000 := by
  by_contra! hM
  let a := 3*h-1
  have ha : 1 ≤ a := by unfold a; omega
  have hb' : a ≤ b := hb
  have ha' : 0 ≤ a := by omega
  have hb0 : 0 ≤ b := by omega
  have h0 : 0 ≤ 3*a^2 + 3*1000000000*a + (1000000000:ℤ)^2 - 3 := by
    nlinarith only [ha, sq_nonneg a]
  have hf : 1000000000 * (3*a^2 + 3*1000000000*a + (1000000000:ℤ)^2 - 3)
      ≤ m * (3*b^2 + 3*m*b + m^2 - 3) := by
    apply mul_le_mul hM _ h0 hm
    gcongr
  let d := h - 1000000000
  have hd : 0 ≤ d := by unfold d; omega
  have hd' : d ≤ 282440699 := by unfold d; omega
  have hd2 : d^2 ≤ (282440699:ℤ)^2 := by gcongr
  have hd3 : d^3 ≤ (282440699:ℤ)^3 := by gcongr
  have hEq : h = d + 1000000000 := by unfold d; omega
  unfold a at hf
  rw [hEq] at hf rel
  linarith only [hf, rel, hd', hd2, hd3]

end A336205

#print axioms A336205.congruence
#print axioms A336205.difference
#print axioms A336205.square_iff
#print axioms A336205.displacement
#print axioms A336205.progression
#print axioms A336205.band
