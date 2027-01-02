import Prior
import Quarters

/-!
Lehmer's congruence with the exact Euler-table definition on the site.
The passage from the alternating formula to Fermat inverses follows the H3 proof
at the pinned revision. We keep the residue instead of specialising it to zero.
-/
namespace Vandiver
open OMA.S_oeis_a198245 Prior

def Good (p : ℕ) : Prop :=
  Nat.Prime p ∧ 3 ≤ p ∧ (p : ℤ) ∣ eulerE ((p-3)/2)

noncomputable def value (p : ℕ) : ZMod p := eulerE ((p-3)/2)

/-- The half-power formula and Fermat's theorem recover the signed residue. -/
theorem lehmer {p : ℕ} (hp : p.Prime) (lp : 3 < p) :
    value p = (-1 : ZMod p)^(p/2) * Intervals.total p (p/4) * (4 : ZMod p)⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    have l : ((2 : ℕ) : ZMod p) ≠ 0 := fun z =>
      (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp z))
    simpa using l
  have half : (∑ i ∈ Finset.range (p/2+1), termQ3 p i) = 0 := (periods p hp lp).1
  have op := hp.odd_of_ne_two (by omega)
  have odd := Nat.odd_iff.mp op
  have expo : 2*((p-3)/2) = p-3 := by omega
  have pos : p-3 ≠ 0 := by omega
  have ferm (x : ZMod p) : x^(p-3) = (x⁻¹)^2 := by
    by_cases h : x = 0
    · simp [h,zero_pow pos]
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,show p-3+2 = p-1 by omega,ZMod.pow_card_sub_one_eq_one h]
  have eq : (∑ j ∈ Finset.range (p/2+1), (-1 : ZMod p)^j * termQ3 p j) =
      2 * (termQ3 p 2 * Intervals.total p (p/4)) := by
    have a := pairEven (termQ3 p) (p/2+1)
    rw [show (p/2+1+1)/2 = p/4+1 by omega, half, zero_add] at a
    rw [a]
    have even (i : ℕ) : termQ3 p (2*i) = termQ3 p 2 * termQ3 p i := by
      simp [termQ3,mul_pow,mul_comm]
    simp_rw [even, ← Finset.mul_sum]
    rfl
  rw [value, formula p op, alt, expo, zero_pow pos, sub_zero]
  have single (j : ℕ) : (-1 : ZMod p)^j * (2*j : ZMod p)^(p-3) =
      termQ3 p 2 * ((-1)^j * termQ3 p j) := by
    rw [ferm]
    simp only [termQ3,Nat.cast_ofNat,mul_inv_rev,mul_pow]
    ring
  simp_rw [single, ← Finset.mul_sum, eq]
  have four : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2^2 by ring]
    exact pow_ne_zero _ two
  rw [show termQ3 p 2 = (4 : ZMod p)⁻¹ by
    simp only [termQ3, Nat.cast_ofNat, inv_pow, show (2 : ZMod p)^2 = 4 by ring]]
  field_simp
  ring

theorem vanishes {p : ℕ} (hp : p.Prime) (lp : 3 < p) :
    Good p ↔ Intervals.total p (p/4) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have four : (4 : ZMod p) ≠ 0 := by
    have pl := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have l : ((4 : ℕ) : ZMod p) ≠ 0 := fun z =>
      (show 4 < p by omega).not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp z))
    simpa using l
  have sz : 3 ≤ p := by omega
  rw [Good, and_iff_right hp, and_iff_right sz, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change value p = 0 ↔ _
  rw [lehmer hp lp]
  simp [four]

#print axioms Vandiver.lehmer
#print axioms Vandiver.vanishes
end Vandiver
