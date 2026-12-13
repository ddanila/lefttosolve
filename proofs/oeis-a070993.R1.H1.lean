import OMAReductions.R_oeis_a070993_R1
import Mathlib

open OMA.S_oeis_a070993 OMA.R_oeis_a070993_R1

private def odds (n i : ℕ) := ((Finset.range i).filter fun j => T^[j] n % 2 ≠ 0).card
private def evens (n i : ℕ) := ((Finset.range i).filter fun j => T^[j] n % 2 = 0).card

namespace HitBounds

-- B = 3^b, C = 2^b, E = 2^e. At an odd endpoint the last
-- step (if present) was a halving, giving the stronger estimates.
private def Inv (n y B C E : ℕ) : Prop :=
  B * (n + 1) ≤ E * y + C ∧
  C * E * (y + 2) ≤ C * B * n + 2 * E * B ∧
  C ≤ 2 * E ∧
  (y % 2 ≠ 0 → C ≤ E ∧ C * E * (y + 1) ≤ C * B * n + E * B)

private theorem halve {n y B C E : ℕ} (h : Inv n y B C E) (he : y % 2 = 0) (cb : C ≤ B) :
    Inv n (y / 2) B C (E * 2) := by
  obtain ⟨hl,hu,hc,_⟩ := h
  have eq : y = 2 * (y / 2) := by omega
  have aux : C * (E * 2) * (y / 2 + 1) ≤ C * B * n + E * 2 * B := by
    conv at hu => lhs; arg 2; arg 1; rw [eq]
    linarith only [hu]
  refine ⟨?_, ?_, by omega, fun _ => ⟨by omega, aux⟩⟩
  · rw [mul_assoc E, ← eq]
    exact hl
  · conv at hu => lhs; arg 2; arg 1; rw [eq]
    linarith only [hu, Nat.mul_le_mul_right E cb]

private theorem triple {n y B C E : ℕ} (h : Inv n y B C E) (ho : y % 2 ≠ 0) :
    Inv n (3 * y + 1) (B * 3) (C * 2) E := by
  obtain ⟨hl,_,_,hs⟩ := h
  obtain ⟨hc,hu⟩ := hs ho
  refine ⟨?_, ?_, by omega, fun he => by omega⟩
  · linarith only [hl,hc]
  · linarith only [hu]

private theorem orbit (n i : ℕ) :
    Inv n (T^[i] n) (3 ^ (odds n i)) (2 ^ (odds n i)) (2 ^ (evens n i)) := by
  induction i with
  | zero => simp [Inv, odds, evens]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    unfold odds evens at *
    by_cases h : T^[i] n % 2 = 0
    · simpa [T, Finset.range_add_one, Finset.filter_insert, h, pow_succ] using halve ih h (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
    · simpa [T, Finset.range_add_one, Finset.filter_insert, h, show T^[i] n % 2 = 1 by omega, pow_succ] using triple ih h

private theorem estimate {n B C E : ℕ} (hc : 1 ≤ C) (cb : C ≤ B)
    (hne : B ≠ E) (hl : B * (n + 1) ≤ E * (n + 1) + C)
    (hu : C * E * (n + 3) ≤ C * B * n + 2 * E * B) :
    C * n ≤ 2 * B ^ 2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · -- The worst denominator is E - B = 1.
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show B + 1 ≤ E from h)
    subst E
    by_contra! hbig
    have hlarge := Nat.mul_le_mul_right d hbig.le
    have hsq : B ≤ B * B := Nat.le_mul_of_pos_left B (hc.trans cb)
    linarith only [hu, hbig, hlarge, hsq, Nat.mul_le_mul_right B hc,
      Nat.mul_le_mul_right d hsq, Nat.zero_le C, Nat.zero_le (C * d)]
  · have hn : n + 1 ≤ C := by
      linarith only [hl, Nat.mul_le_mul_right (n + 1) (show E + 1 ≤ B from h)]
    have hprod := Nat.mul_le_mul cb (show n ≤ B by omega)
    linarith only [hprod, Nat.zero_le (B * B)]

end HitBounds

open HitBounds in
theorem OMA.solution : OMA.R_oeis_a070993_R1.H1 := by
  intro n i hit
  have inv := orbit n i
  rw [hit] at inv
  obtain ⟨hl,hu,_,_⟩ := inv
  refine ⟨hl,hu,estimate (show 1 ≤ 2 ^ (odds n i) from Nat.succ_le_of_lt (by positivity)) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _) ?_ hl hu⟩
  intro heq
  change 3 ^ odds n i = 2 ^ evens n i at heq
  have he : (evens n i) = 0 := by
    by_contra h
    have hodd : Odd (3 ^ (odds n i) : ℕ) := (by decide : Odd (3 : ℕ)).pow
    rw [heq] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two.pow_of_ne_zero h)
  rw [he, pow_zero] at heq hu
  rw [heq] at hu
  have hc : 0 < 2 ^ (odds n i) := by positivity
  linarith only [hu,hc]
