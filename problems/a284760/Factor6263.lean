import Prime6263Direct
import PrimeBatch1009
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem residue_9551 :
    (∑ i ∈ range 9551, modularPower (9551 ^ 2) i (6263 * 9551 - 3)) % 9551 ^ 2 = 7870024 := by
  decide +kernel

private theorem cast_moment_eq_zero (p a k : ℕ)
    (h : (p : ℤ) ^ a ∣ rangeMoment ℤ p k) :
    rangeMoment (ZMod (p ^ a)) p k = 0 := by
  rw [← Nat.cast_pow] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  change Int.castRingHom (ZMod (p ^ a)) (rangeMoment ℤ p k) = 0 at hz
  simpa only [rangeMoment, map_sum, map_pow, map_natCast] using hz

private theorem square_moment_not_dvd_of_residue (q k : ℕ)
    (hres : (∑ i ∈ range q, modularPower (q ^ 2) i k) % q ^ 2 ≠ 0) :
    ¬ (q : ℤ) ^ 2 ∣ rangeMoment ℤ q k := by
  intro hd
  let residue := (∑ i ∈ range q, modularPower (q ^ 2) i k) % q ^ 2
  have hz := cast_moment_eq_zero q 2 k hd
  have he := scaled_moment_eq_of_modular_sum q 0 2 k residue rfl
  change (q : ZMod (q ^ 2)) ^ 0 * _ = _ at he
  simp only [pow_zero, one_mul] at he
  rw [he, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hz
  exact hres (by simpa only [residue, Nat.mod_mod] using hz)

private theorem square_moment_of_quartic_zero_at_cofactor (q : ℕ) (hq : q.Prime)
    (hn : 7 ≤ 6263 * q) (ho : Odd (6263 * q))
    (hd : (6263 * q) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * q), i ^ (6263 * q - 2)) :
    (q : ℤ) ^ 2 ∣ rangeMoment ℤ q (6263 * q - 3) := by
  have hc := ((prime_obstructions_of_quartic_zero _ (by omega) ho hd).2 q hq (dvd_mul_left _ _)).2
  exact (pow_dvd_pow (q : ℤ) (by decide : 2 ≤ 3)).trans hc

/-- A nonzero modular-square residue excludes quartic vanishing at a prime cofactor. -/
theorem not_quartic_zero_of_6263_cofactor_residue (q : ℕ) (hq : q.Prime)
    (hn : 7 ≤ 6263 * q) (ho : Odd (6263 * q))
    (hres : (∑ i ∈ range q, modularPower (q ^ 2) i (6263 * q - 3)) % q ^ 2 ≠ 0) :
    ¬ (6263 * q) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * q), i ^ (6263 * q - 2) := by
  intro hd
  exact square_moment_not_dvd_of_residue q (6263 * q - 3) hres
    (square_moment_of_quartic_zero_at_cofactor q hq hn ho hd)

/-- For a larger prime cofactor, the square test can use the fixed exponent 6260. -/
theorem not_quartic_zero_of_6263_cofactor_reduced_residue (q : ℕ) (hq : q.Prime)
    (hgt : 6263 < q) (hn : 7 ≤ 6263 * q) (ho : Odd (6263 * q))
    (hres : (∑ i ∈ range q, modularPower (q ^ 2) i 6260) % q ^ 2 ≠ 0) :
    ¬ (6263 * q) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * q), i ^ (6263 * q - 2) := by
  intro hd
  let : Fact q.Prime := ⟨hq⟩
  have hs := square_moment_of_quartic_zero_at_cofactor q hq hn ho hd
  have hr := (semiprime_large_factor_square_test 6263 q (by decide) hgt).mp hs
  exact square_moment_not_dvd_of_residue q 6260 hres hr

/-- Below the certified cutoff, a quartic-zero composite divisible by 6263
must have a prime cofactor in the forced class. -/
theorem quartic_zero_6263_has_prime_cofactor_with (n cutoff factorCutoff : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n) (hbound : n < 6263 * cutoff)
    (hcutoff : cutoff ≤ factorCutoff ^ 2)
    (hexclude : ∀ p, p.Prime → 5 ≤ p → p < factorCutoff → p ∣ n →
      ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2))
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q < cutoff, n = 6263 * q ∧ q.Prime ∧ q ≡ 3289 [MOD 6262] := by
  have hclass := quartic_zero_6263_class n hn ho hfactor hd
  obtain ⟨q, rfl⟩ := hfactor
  have hqgt : 1 < q := by
    by_contra! h
    obtain (rfl | rfl) : q = 0 ∨ q = 1 := by omega
    · simp at hn
    · simp only [mul_one] at hcomp
      exact hcomp (by norm_num)
  have hqlt : q < cutoff := (Nat.mul_lt_mul_left (by decide : 0 < 6263)).mp hbound
  have hqprime : q.Prime := by
    by_contra hq
    let r := q.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega : q ≠ 1)
    have hrd : r ∣ 6263 * q := dvd_mul_of_dvd_right (Nat.minFac_dvd q) 6263
    have hr' := Nat.minFac_sq_le_self (by omega : 0 < q) hq
    have hrlt : r < factorCutoff := by
      by_contra! h
      exact (not_le_of_gt hqlt) (hcutoff.trans
        ((Nat.pow_le_pow_left h 2).trans hr'))
    have hr5 := ((prime_obstructions_of_quartic_zero _ (by omega) ho hd).2 r hr hrd).1
    exact hexclude r hr hr5 hrlt hrd hd
  have hqclass : q ≡ 3289 [MOD 6262] := by
    have h : 6263 ≡ 1 [MOD 6262] := by decide
    have hmul : 6263 * q ≡ q [MOD 6262] := by simpa only [one_mul] using h.mul_right q
    exact hmul.symm.trans hclass
  exact ⟨q, hqlt, rfl, hqprime, hqclass⟩

theorem quartic_zero_6263_has_prime_cofactor (n cutoff : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n) (hbound : n < 6263 * cutoff)
    (hcutoff : cutoff ≤ 1010 ^ 2) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q < cutoff, n = 6263 * q ∧ q.Prime ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_with n cutoff 1010 hn ho hcomp hfactor hbound hcutoff _ hd
  intro p hprime h5 hp hpn
  let : Fact p.Prime := ⟨hprime⟩
  exact not_quartic_zero_of_prime_dvd_up_to_1009 n p hn ho h5 (by omega) hpn

set_option maxRecDepth 8192 in
/-- The first admissible prime cofactor, 9551, fails its square test. -/
theorem not_quartic_zero_of_composite_with_6263_lt (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hfactor : 6263 ∣ n) (hbound : n < 6263 * 47123) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  obtain ⟨q, hqlt, rfl, hqprime, hqclass⟩ :=
    quartic_zero_6263_has_prime_cofactor n 47123 hn ho hcomp hfactor hbound (by decide) hd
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
  have hres : (∑ i ∈ range 9551, modularPower (9551 ^ 2) i (6263 * 9551 - 3)) %
      9551 ^ 2 ≠ 0 := by
    rw [residue_9551]
    decide
  exact not_quartic_zero_of_6263_cofactor_residue 9551 hqprime hn ho hres hd

end OMA.A284760
