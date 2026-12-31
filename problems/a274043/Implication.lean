import OMAReductions.R_oeis_a274043_R1
import Comparisons.Target
import Comparisons.Tunnell

/-!
Two comparisons for the residue claim of A274043. The first uses
Mingze Gao's A1Expected, imported verbatim. The second uses the
primitive criterion, with the modular obstruction behind Mark Vladimir
Prizmic's congruentNumber_of_mod_eight_of_tunnell. Work directly
in the site's finite cubes, using moduli 8 and 4 respectively.
-/

namespace PrimitiveResidues
open OMA.S_oeis_a274043

theorem gao (h : A1Expected) : (type_of% @OMA.S_oeis_a274043.main) := by
  intro n hs hr
  obtain ⟨a, b, c, ha, hb, hc, hp, e⟩ := h hr
  exact ⟨hs, a, b, c, ha, hb, hc, hp, by rw [e]; ring⟩

theorem large (h : A1Expected) : OMA.R_oeis_a274043_R1.H2 :=
  fun n _ hs hr => (gao h n hs hr).2

open OMA.S_oeis_a006991_c2 in
private theorem zero_count (a c n r : ℕ) [NeZero r]
    (h : ∀ x y z : ZMod r, a * x ^ 2 + y ^ 2 + c * z ^ 2 ≠ (n : ZMod r)) :
    quadraticCount a 1 c n = 0 := by
  unfold quadraticCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨x, y, z⟩ ht
  have he := (Finset.mem_filter.mp ht).2
  have e := congrArg (Int.cast : ℤ → ZMod r) he
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_one, one_mul] at e
  exact h x y z e

open OMA.S_oeis_a006991_c2 in
theorem criterion {n : ℕ} (hr : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) :
    TunnellCriterion n := by
  unfold TunnellCriterion
  split
  · have h : n / 2 % 4 = 3 := by omega
    have e : (↑(n / 2) : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod (n / 2) 4, h]
      rfl
    unfold EvenTunnellCriterion
    rw [zero_count 4 8 (n / 2) 4 (by rw [e]; decide),
        zero_count 4 32 (n / 2) 4 (by rw [e]; decide), mul_zero]
  · have e : (n : ZMod 8) = 5 ∨ (n : ZMod 8) = 7 := by
      rw [← ZMod.natCast_mod n 8]
      have h : n % 8 = 5 ∨ n % 8 = 7 := by omega
      rcases h with h | h <;> rw [h] <;> decide
    unfold OddTunnellCriterion
    rw [zero_count 2 8 n 8 (by rcases e with e | e <;> rw [e] <;> decide),
        zero_count 2 32 n 8 (by rcases e with e | e <;> rw [e] <;> decide), mul_zero]

theorem via_Tunnell (h : TunnellComparison.Four) : (type_of% @OMA.S_oeis_a274043.main) := by
  intro n hs hr
  exact ⟨hs, (TunnellComparison.compare.mp h n (Nat.pos_of_ne_zero hs.ne_zero) hs).mpr
    (criterion hr)⟩

#print axioms gao
#print axioms large
#print axioms criterion
#print axioms via_Tunnell
end PrimitiveResidues
