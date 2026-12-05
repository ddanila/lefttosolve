import QuarticPairing
import TriangleRecurrence

namespace OMA.A284760

open Finset

private theorem prime_mem_of_dvd_prod {r : ℕ} (hr : r.Prime) (factors : List ℕ)
    (hprime : ∀ q ∈ factors, q.Prime) (hdvd : r ∣ factors.prod) : r ∈ factors := by
  induction factors with
  | nil => simp only [Nat.dvd_one.mp hdvd, Nat.not_prime_one] at hr
  | cons q qs ih =>
    rw [List.prod_cons, hr.dvd_mul] at hdvd
    rcases hdvd with hdvd | hdvd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hr (hprime q List.mem_cons_self)).mp hdvd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun q' hq => hprime q' (List.mem_cons_of_mem q hq)) hdvd))

/-- A complete prime factorization and modular powers certify the generator order. -/
theorem primeShortlist_orderOf (p g : ℕ) (factors : List ℕ) (hp : 2 ≤ p)
    (hprod : factors.prod = p - 1)
    (hpow : npowBinRec (p - 1) (g : ZMod p) = 1)
    (hcheck : factors.all (fun r => decide (r.Prime ∧
      npowBinRec ((p - 1) / r) (g : ZMod p) ≠ 1)) = true) :
    orderOf (g : ZMod p) = p - 1 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · simpa only [npowBinRec_eq_pow] using hpow
  · intro r hr hd
    have hc (q : ℕ) (hq : q ∈ factors) := of_decide_eq_true (List.all_eq_true.mp hcheck q hq)
    have hm := prime_mem_of_dvd_prod hr factors (fun q hq => (hc q hq).1) (hprod ▸ hd)
    simpa only [npowBinRec_eq_pow] using (hc r hm).2

/-- The scan's square row reduces to this exponent for the cube test.
Reducing first handles the last row, which wraps to class 1. -/
def primeCubeExponent (p j : ℕ) : ℕ :=
  (3 * (p - 1) + 2 * p * j) % (p * (p - 1))

theorem quartic_zero_has_prime_shortlist_row (n p m g : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hcard : 2 * m + 1 = p) (horder : orderOf (g : ZMod p) = p - 1)
    (hg : g.Coprime (p ^ 2)) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ j ∈ primeSquareRows p m g hg,
      n ≡ 2 * j + 3 [MOD p - 1] ∧
      (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (primeCubeExponent p j) := by
  obtain ⟨t, hodd, hc, hcube⟩ :=
    admissible_prime_cube_class_of_quartic_zero n p hn ho hp hpn hd
  let k := p * t.val - 3
  have htpos := hodd.pos
  have hpt : p ≤ p * t.val := by simpa using Nat.mul_le_mul_left p htpos
  have hpos : k ≠ 0 := by dsimp [k]; omega
  have hsqDvd := (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3)).trans hcube
  rw [← Nat.cast_pow] at hsqDvd
  have hsq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hsqDvd
  change Int.castRingHom (ZMod (p ^ 2)) _ = 0 at hsq
  rw [← powerSum_eq_rangeMoment (by omega) hpos] at hsq
  simp only [powerSum, map_sum, map_pow, map_natCast] at hsq
  obtain ⟨j, hj, hjmod⟩ :=
    admissible_class_has_chirp_exponent p m t.val (by omega) hcard t.isLt hodd
  rw [prime_square_moment_eq_of_modEq _ _ _ hjmod] at hsq
  have hmem := (mem_primeSquareRows_iff p m j g hj hcard horder hg).mpr hsq
  have hlt : k < p * (p - 1) := by
    have hle : p * t.val ≤ p * (p - 1) := Nat.mul_le_mul_left p (Nat.le_pred_of_lt t.isLt)
    dsimp [k]
    omega
  have he : k = primeCubeExponent p j := by
    change k % (p * (p - 1)) = primeCubeExponent p j at hjmod
    rwa [Nat.mod_eq_of_lt hlt] at hjmod
  have hclass : t.val ≡ 2 * j + 3 [MOD p - 1] := by
    have h := hjmod.of_dvd (dvd_mul_left (p - 1) p)
    have hbase : p ≡ 1 [MOD p - 1] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr (dvd_refl _)).symm
    have hshift : p * t.val ≡ p * (2 * j + 3) [MOD p - 1] := by
      have hh := h.add_right 3
      change k + 3 ≡ 3 * (p - 1) + 2 * p * j + 3 [MOD p - 1] at hh
      rw [show k + 3 = p * t.val by dsimp [k]; omega] at hh
      convert hh.trans _ using 1
      have hz : 3 * (p - 1) ≡ 0 [MOD p - 1] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      have hp3 : 3 * p ≡ 3 [MOD p - 1] := by simpa using hbase.mul_left 3
      have hadd := (hz.add (Nat.ModEq.refl (2 * p * j))).add hp3.symm
      simpa only [zero_add, show 2 * p * j + 3 * p = p * (2 * j + 3) by ring] using hadd
    simpa only [one_mul] using ((hbase.mul_right t.val).symm.trans hshift).trans
      (hbase.mul_right (2 * j + 3))
  exact ⟨j, hmem, hc.trans hclass, he ▸ hcube⟩

/-- Only the shortlisted rows need a modular power-sum computation at p³. -/
theorem not_quartic_zero_of_prime_shortlist (n p m g : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hcard : 2 * m + 1 = p) (horder : orderOf (g : ZMod p) = p - 1)
    (hg : g.Coprime (p ^ 2))
    (hrows : ∀ j ∈ primeSquareRows p m g hg,
      (∑ i ∈ range p, modularPower (p ^ 3) i (primeCubeExponent p j)) % p ^ 3 ≠ 0) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  obtain ⟨j, hj, _, hcube⟩ :=
    quartic_zero_has_prime_shortlist_row n p m g hn ho hp hpn hcard horder hg hd
  let k := primeCubeExponent p j
  let residue := (∑ i ∈ range p, modularPower (p ^ 3) i k) % p ^ 3
  have hz := scaled_moment_eq_of_modular_sum p 0 3 k residue rfl
  change (p : ZMod (p ^ 3)) ^ 0 * _ = _ at hz
  simp only [pow_zero, one_mul] at hz
  rw [← Nat.cast_pow] at hcube
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hcube
  change Int.castRingHom (ZMod (p ^ 3)) _ = 0 at hm
  simp only [rangeMoment, map_sum, map_pow, map_natCast] at hm
  change rangeMoment (ZMod (p ^ 3)) p k = 0 at hm
  rw [hz, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hm
  exact hrows j hj (by simpa only [residue, Nat.mod_mod] using hm)

private def checkCubeRows (p : ℕ) (rows : List ℕ) : Bool :=
  rows.all fun j =>
    decide ((∑ i ∈ range p, modularPower (p ^ 3) i (primeCubeExponent p j)) % p ^ 3 ≠ 0)

def primeShortlistCheck (p m g : ℕ) (hg : g.Coprime (p ^ 2)) : Bool :=
  checkCubeRows p (primeSquareRows p m g hg)

theorem not_quartic_zero_of_prime_shortlist_check (n p m g : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hcard : 2 * m + 1 = p) (horder : orderOf (g : ZMod p) = p - 1)
    (hg : g.Coprime (p ^ 2)) (hcheck : primeShortlistCheck p m g hg = true) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_prime_shortlist n p m g hn ho hp hpn hcard horder hg
  intro j hj
  exact of_decide_eq_true (List.all_eq_true.mp hcheck j hj)

/-- Data sufficient to check a prime's complete square and cube shortlist. -/
structure PrimeShortlistSeed where
  p : ℕ
  generator : ℕ
  factors : List ℕ

private def PrimeShortlistSeed.checkWith (s : PrimeShortlistSeed)
    (rows : (p m g : ℕ) → g.Coprime (p ^ 2) → List ℕ) : Bool :=
  if hg : s.generator.Coprime (s.p ^ 2) then
    decide (5 ≤ s.p ∧ 2 * (s.p / 2) + 1 = s.p ∧ s.factors.prod = s.p - 1 ∧
      npowBinRec (s.p - 1) (s.generator : ZMod s.p) = 1) &&
      s.factors.all (fun r => decide (r.Prime ∧
        npowBinRec ((s.p - 1) / r) (s.generator : ZMod s.p) ≠ 1)) &&
      checkCubeRows s.p (rows s.p (s.p / 2) s.generator hg)
  else false

def PrimeShortlistSeed.check (s : PrimeShortlistSeed) : Bool :=
  s.checkWith primeSquareRows

def PrimeShortlistSeed.checkRecurrence (s : PrimeShortlistSeed) : Bool :=
  s.checkWith recurrenceSquareRows

theorem PrimeShortlistSeed.checkRecurrence_eq (s : PrimeShortlistSeed) :
    s.checkRecurrence = s.check := by
  simp only [checkRecurrence, check, checkWith, recurrenceSquareRows_eq]

theorem PrimeShortlistSeed.sound (s : PrimeShortlistSeed) (n : ℕ) [Fact s.p.Prime]
    (hs : s.check = true) (hn : 7 ≤ n) (ho : Odd n) (hpn : s.p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  unfold check checkWith at hs
  split at hs
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hp, hcard, hprod, hpow⟩, hcheck⟩, hrows⟩ := hs
    exact not_quartic_zero_of_prime_shortlist_check n s.p (s.p / 2) s.generator
      hn ho hp hpn hcard (primeShortlist_orderOf s.p s.generator s.factors
        (by omega) hprod hpow hcheck) hg hrows
  · simp at hs

theorem not_quartic_zero_of_checked_seeds (n p : ℕ) [Fact p.Prime]
    (seeds : List PrimeShortlistSeed) (hcheck : seeds.all PrimeShortlistSeed.check = true)
    (hp : p ∈ seeds.map PrimeShortlistSeed.p) (hn : 7 ≤ n) (ho : Odd n) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
  exact s.sound n (List.all_eq_true.mp hcheck s hs) hn ho hpn

theorem not_quartic_zero_of_checked_recurrence_seeds (n p : ℕ) [Fact p.Prime]
    (seeds : List PrimeShortlistSeed) (hcheck : seeds.all PrimeShortlistSeed.checkRecurrence = true)
    (hp : p ∈ seeds.map PrimeShortlistSeed.p) (hn : 7 ≤ n) (ho : Odd n) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_checked_seeds n p seeds _ hp hn ho hpn
  apply List.all_eq_true.mpr
  intro s hs
  rw [← s.checkRecurrence_eq]
  exact List.all_eq_true.mp hcheck s hs

end OMA.A284760
