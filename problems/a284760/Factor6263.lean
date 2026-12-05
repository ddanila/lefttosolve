import Prime6263Direct
import PrimeBatch1009
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem residue_9551 :
    (∑ i ∈ range 9551, modularPower (9551 ^ 2) i 59817910) % 9551 ^ 2 = 7870024 := by
  decide +kernel

private theorem moment_9551_ne_zero :
    rangeMoment (ZMod (9551 ^ 2)) 9551 59817910 ≠ 0 := by
  have he := scaled_moment_eq_of_modular_sum 9551 0 2 59817910 7870024 residue_9551
  change (9551 : ZMod (9551 ^ 2)) ^ 0 * _ = _ at he
  simp only [pow_zero, one_mul] at he
  rw [he]
  decide

private theorem cast_moment_eq_zero (p a k : ℕ)
    (h : (p : ℤ) ^ a ∣ rangeMoment ℤ p k) :
    rangeMoment (ZMod (p ^ a)) p k = 0 := by
  rw [← Nat.cast_pow] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  change Int.castRingHom (ZMod (p ^ a)) (rangeMoment ℤ p k) = 0 at hz
  simpa only [rangeMoment, map_sum, map_pow, map_natCast] using hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The first possible prime cofactor in the forced class is excluded by its
square test. The next possible cofactor is at least 47123. -/
theorem not_quartic_zero_of_composite_with_6263_lt (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n) (hbound : n < 6263 * 47123) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  have hclass := quartic_zero_6263_class n hn ho hfactor hd
  obtain ⟨q, rfl⟩ := hfactor
  have hqgt : 1 < q := by
    by_contra! h
    obtain (rfl | rfl) : q = 0 ∨ q = 1 := by omega
    · simp at hn
    · simp only [mul_one] at hcomp
      exact hcomp (by norm_num)
  have hqlt : q < 47123 := (Nat.mul_lt_mul_left (by decide : 0 < 6263)).mp hbound
  have hqprime : q.Prime := by
    by_contra hq
    let r := q.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega : q ≠ 1)
    have hrd : r ∣ 6263 * q := dvd_mul_of_dvd_right (Nat.minFac_dvd q) 6263
    have hr' := Nat.minFac_sq_le_self (by omega : 0 < q) hq
    have hrle : r ≤ 1009 := by
      by_contra! h
      exact (not_le_of_gt hqlt) ((by decide : 47123 ≤ 1010 ^ 2).trans
        ((Nat.pow_le_pow_left h 2).trans hr'))
    have hr5 := ((prime_obstructions_of_quartic_zero _ (by omega) ho hd).2 r hr hrd).1
    let : Fact r.Prime := ⟨hr⟩
    exact not_quartic_zero_of_prime_dvd_up_to_1009 _ r hn ho hr5 hrle hrd hd
  have hqclass : q ≡ 3289 [MOD 6262] := by
    have h : 6263 ≡ 1 [MOD 6262] := by decide
    have hmul : 6263 * q ≡ q [MOD 6262] := by simpa only [one_mul] using h.mul_right q
    exact hmul.symm.trans hclass
  have hqmod : q % 6262 = 3289 := hqclass
  have hqeq : 3289 + 6262 * (q / 6262) = q := by
    rw [← hqmod]
    exact Nat.mod_add_div _ _
  have small : ∀ i : Fin 7, (3289 + 6262 * i.val).Prime → 3289 + 6262 * i.val = 9551 := by
    intro i
    fin_cases i <;> norm_num
  have hqexact : q = 9551 := by
    have h := small ⟨q / 6262, by omega⟩
    change (3289 + 6262 * (q / 6262)).Prime → 3289 + 6262 * (q / 6262) = 9551 at h
    rw [hqeq] at h
    exact h hqprime
  subst q
  have hdiv : 9551 ∣ 6263 * 9551 := dvd_mul_left _ _
  have hc := ((prime_obstructions_of_quartic_zero _ (by omega) ho hd).2 9551 hqprime hdiv).2
  have hs := (pow_dvd_pow (9551 : ℤ) (by decide : 2 ≤ 3)).trans hc
  exact moment_9551_ne_zero (cast_moment_eq_zero 9551 2 59817910 hs)

end OMA.A284760
