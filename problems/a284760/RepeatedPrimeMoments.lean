import QuarticPairing

namespace OMA.A284760

open Finset

/-- The truncated Fermat-period expansion for a scaled prime moment. -/
def shortPrimeMoment (R : Type*) [CommRing R] (p a b k c : ℕ) : R :=
  ∑ i ∈ Ico 1 p, ∑ j ∈ range b,
    (p : R) ^ a * (i : R) ^ k * ((i : R) ^ (p - 1) - 1) ^ j * (c.choose j : R)

/-- After multiplying by p^a, only the first b terms in the
Fermat-period binomial expansion survive modulo p^(a+b). -/
theorem scaled_prime_moment_short_period (p a b k c : ℕ) [Fact p.Prime]
    (hk : k ≠ 0) (hb : b ≤ c + 1) :
    let R := ZMod (p ^ (a + b))
    (p : R) ^ a * rangeMoment R p (k + c * (p - 1)) =
      shortPrimeMoment R p a b k c := by
  let R := ZMod (p ^ (a + b))
  have hp : p.Prime := Fact.out
  have hpa : (p : R) ^ (a + b) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  change (p : R) ^ a * rangeMoment R p _ = _
  unfold rangeMoment shortPrimeMoment
  rw [sum_range_eq_add_Ico _ hp.pos, Nat.cast_zero, zero_pow (by omega), zero_add, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi0 : (i : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt (mem_Ico.mp hi).2)
      (Nat.le_of_dvd (mem_Ico.mp hi).1 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hdiv : (p : ℤ) ∣ (i : ℤ) ^ (p - 1) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod p) _ = 0
    simp only [map_sub, map_pow, map_one, map_natCast, sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one hi0
  obtain ⟨z, hz⟩ := hdiv
  let d : R := (i : R) ^ (p - 1) - 1
  have hd : d = (p : R) * (z : R) := by
    simpa only [d, map_sub, map_pow, map_one, map_mul, map_natCast, Int.coe_castRingHom] using
      congrArg (Int.castRingHom R) hz
  have hbase : (i : R) ^ (p - 1) = d + 1 := by dsimp [d]; ring
  change (p : R) ^ a * (i : R) ^ (k + c * (p - 1)) =
    ∑ j ∈ range b, (p : R) ^ a * (i : R) ^ k * d ^ j * (c.choose j : R)
  rw [pow_add (i : R) k, pow_mul' (i : R) c, hbase, ← mul_assoc, add_pow d 1, mul_sum]
  simp only [one_pow, mul_one, mul_assoc]
  symm
  apply sum_subset (range_mono hb)
  intro j _ hj
  have hbj : b ≤ j := Nat.le_of_not_gt fun h => hj (mem_range.mpr h)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hbj
  rw [hd, mul_pow, pow_add (p : R) b t]
  have hzero : (p : R) ^ a * (p : R) ^ b = 0 := by
    rw [← pow_add (p : R) a b, hpa]
  linear_combination ((z : R) ^ (b + t) * (p : R) ^ t * (i : R) ^ k *
    (c.choose (b + t) : R)) * hzero

/-- The canonical exponent for a repeated prime is a Fermat-period
shift of the least exponent k modulo p−1. -/
theorem repeated_prime_exponent_eq (p k : ℕ) (hp : 1 ≤ p) :
    p ^ 2 * (k + 3) - 3 = k + ((k + 3) * (p + 1)) * (p - 1) := by
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hprod : k + 3 ≤ p ^ 2 * (k + 3) := by
    simpa using Nat.mul_le_mul_right (k + 3) hp2
  have hsub : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have hmul : (p + 1) * p = p ^ 2 + p := by ring
    rw [hmul]
    omega
  rw [Nat.mul_assoc, hsub, Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm (k + 3) (p ^ 2)]
  omega

private theorem repeated_prime_exponent_bounds (p k : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (hk : 4 ≤ k) (he : Even k) :
    let e : ℕ := p ^ 2 * (k + 3) - 3
    6 ≤ e ∧ Even e := by
  let e : ℕ := p ^ 2 * (k + 3) - 3
  let c := (k + 3) * (p + 1)
  have heq : e = k + c * (p - 1) := repeated_prime_exponent_eq p k (by omega)
  have hc : k + 3 ≤ c := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hl : 6 ≤ e := by
    have H := Nat.mul_le_mul hc (show 1 ≤ p - 1 by omega)
    rw [mul_one] at H
    omega
  have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hperiod : Even (p - 1) := by
    obtain ⟨u, hu⟩ := ho
    exact ⟨u, by omega⟩
  have hev : Even e := heq.symm ▸ he.add (hperiod.mul_left c)
  exact ⟨hl, hev⟩

/-- At the repeated-prime exponent the fifth-power test uses only the
base exponents k, k−2 and p−1. The inner expansions stop at four and
two terms, respectively. -/
theorem repeated_prime_fifth_moment_short (p k : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (hk : 4 ≤ k) (he : Even k) :
    let R := ZMod (p ^ 5)
    let e : ℕ := p ^ 2 * (k + 3) - 3
    let c := (k + 3) * (p + 1)
    (6 : R) * rangeMoment R (p ^ 2) e =
      6 * shortPrimeMoment R p 1 4 k c +
        (e : R) * (↑(e - 1 : ℕ) : R) * ((p : R) ^ 2 - 1) *
          shortPrimeMoment R p 3 2 (k - 2) c := by
  let R := ZMod (p ^ 5)
  let e : ℕ := p ^ 2 * (k + 3) - 3
  let c := (k + 3) * (p + 1)
  have heq : e = k + c * (p - 1) := repeated_prime_exponent_eq p k (by omega)
  have hc : k + 3 ≤ c := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨hl, hev⟩ := repeated_prime_exponent_bounds p k hp hk he
  have hu := scaled_prime_moment_short_period p 1 4 k c (by omega) (by omega)
  have hd := scaled_prime_moment_short_period p 3 2 (k - 2) c (by omega) (by omega)
  change (p : R) ^ 1 * rangeMoment R p (k + c * (p - 1)) = _ at hu
  change (p : R) ^ 3 * rangeMoment R p (k - 2 + c * (p - 1)) = _ at hd
  rw [pow_one, ← heq] at hu
  rw [show k - 2 + c * (p - 1) = e - 2 by omega] at hd
  have h := square_prime_moment_mod_fifth p e hp hl hev
  change (6 : R) * rangeMoment R (p ^ 2) e = _ at h ⊢
  linear_combination h + 6 * hu +
    (e : R) * (↑(e - 1 : ℕ) : R) * ((p : R) ^ 2 - 1) * hd

/-- A nonzero short-form residue excludes a quartic zero at a repeated
prime whenever the canonical exponent matches the input. -/
theorem not_quartic_zero_of_short_fifth_residue (n p k : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 7 ≤ p) (hpn : p ^ 2 ∣ n)
    (hk : 4 ≤ k) (he : Even k)
    (hclass : (n - 3) % (p ^ 2 * (p - 1)) = p ^ 2 * (k + 3) - 3)
    (hres :
      let R := ZMod (p ^ 5)
      let e : ℕ := p ^ 2 * (k + 3) - 3
      let c := (k + 3) * (p + 1)
      6 * shortPrimeMoment R p 1 4 k c +
        (e : R) * (↑(e - 1 : ℕ) : R) * ((p : R) ^ 2 - 1) *
          shortPrimeMoment R p 3 2 (k - 2) c ≠ 0) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  obtain ⟨hmin, hev⟩ := repeated_prime_exponent_bounds p k hp hk he
  apply not_quartic_zero_of_prime_square_dvd_fifth_residue n p hn ho hp hpn
  · simpa only [hclass] using hmin
  · simpa only [hclass] using hev
  · rwa [hclass, repeated_prime_fifth_moment_short p k hp hk he]

private theorem cofactor_prime_power_mod_pred (c p a : ℕ) (hp : p.Prime) :
    c * p ^ a ≡ c [MOD p - 1] := by
  have hpmod : p ≡ 1 [MOD p - 1] :=
    ((Nat.modEq_iff_dvd' hp.one_le).mpr (dvd_refl _)).symm
  simpa only [one_pow, mul_one] using (hpmod.pow a).mul_left c

/-- The short Bernoulli index depends only on c modulo p−1,
regardless of the exponent or the relative sizes of c and p. -/
theorem cofactor_prime_power_reduced_bernoulli_admissible (c p a : ℕ) [Fact p.Prime]
    (hc : Odd c) (hc7 : 7 ≤ c) (hp7 : 7 ≤ p) (ha : a ≠ 0)
    (hd : (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2)) :
    bernoulliCubeAdmissible p ((c - 3) % (p - 1)) := by
  let n := c * p ^ a
  have hp : p.Prime := Fact.out
  have hpow : 1 ≤ p ^ a := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hn : 7 ≤ n := by
    exact hc7.trans (by simpa [n] using Nat.mul_le_mul_left c hpow)
  have ho : Odd n := hc.mul ((hp.odd_of_ne_two (by omega)).pow)
  have hdvd : p ∣ n := dvd_mul_of_dvd_right (dvd_pow_self p ha) c
  have hmod : n ≡ c [MOD p - 1] := cofactor_prime_power_mod_pred c p a hp
  have hsub := hmod.sub (by omega : 3 ≤ n) (by omega : 3 ≤ c) (Nat.ModEq.refl 3)
  change (n - 3) % (p - 1) = (c - 3) % (p - 1) at hsub
  rw [← hsub]
  exact quartic_zero_bernoulli_combo_index n p hn ho (by omega) hdvd hd

/-- For every positive exponent a, a prime p above its odd cofactor c
must pass the same two short Bernoulli tests for c * p^a. -/
theorem cofactor_prime_power_bernoulli_admissible (c p a : ℕ) [Fact p.Prime]
    (hc : Odd c) (hc7 : 7 ≤ c) (hcp : c < p) (ha : a ≠ 0)
    (hd : (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2)) :
    bernoulliCubeAdmissible p (c - 3) := by
  have h := cofactor_prime_power_reduced_bernoulli_admissible c p a hc hc7 (by omega) ha hd
  rwa [Nat.mod_eq_of_lt (by omega : c - 3 < p - 1)] at h

/-- Above a fixed odd cofactor, every repeated power of p has the
same fifth-power representative. This lets one residue exclude all
exponents a ≥ 2 for the same pair (c, p). -/
theorem cofactor_prime_power_fifth_exponent (c p a : ℕ) [Fact p.Prime]
    (hc7 : 7 ≤ c) (hcp : c < p) (ha : 2 ≤ a) :
    (c * p ^ a - 3) % (p ^ 2 * (p - 1)) = p ^ 2 * c - 3 := by
  have hp : p.Prime := Fact.out
  have hdiv : p ^ 2 ∣ c * p ^ a := dvd_mul_of_dvd_right (pow_dvd_pow p ha) c
  have h2 : c * p ^ a ≡ p ^ 2 * c [MOD p ^ 2] :=
    (Nat.modEq_zero_iff_dvd.mpr hdiv).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (p ^ 2) c)).symm
  have hp2 : p ^ 2 * c ≡ c [MOD p - 1] := by
    simpa only [Nat.mul_comm (p ^ 2) c] using cofactor_prime_power_mod_pred c p 2 hp
  have hpred : c * p ^ a ≡ p ^ 2 * c [MOD p - 1] :=
    (cofactor_prime_power_mod_pred c p a hp).trans hp2.symm
  have hcop := ((Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)).pow_left 2
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, hpred⟩
  have hn : c ≤ c * p ^ a := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
  have he : c ≤ p ^ 2 * c := Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  have hsub := hmod.sub (by omega : 3 ≤ c * p ^ a) (by omega : 3 ≤ p ^ 2 * c)
    (Nat.ModEq.refl 3)
  have hbound : p ^ 2 * c - 3 < p ^ 2 * (p - 1) := by
    have hle := Nat.mul_le_mul_left (p ^ 2) (show c ≤ p - 1 by omega)
    omega
  change _ = (p ^ 2 * c - 3) % (p ^ 2 * (p - 1)) at hsub
  simpa only [Nat.mod_eq_of_lt hbound] using hsub

/-- To exclude every repeated prime power above one fixed cofactor,
only primes dividing the numerator of B_(c−3) need a residue check. -/
theorem not_quartic_zero_of_fixed_cofactor_short_fifth_screen
    (c : ℕ) (hc : Odd c) (hc7 : 7 ≤ c)
    (hcert : ∀ p : ℕ, p.Prime → c < p → (p : ℤ) ∣ (bernoulli (c - 3)).num →
      let R := ZMod (p ^ 5)
      let k := c - 3
      let e : ℕ := p ^ 2 * c - 3
      let j := c * (p + 1)
      6 * shortPrimeMoment R p 1 4 k j +
        (e : R) * (↑(e - 1 : ℕ) : R) * ((p : R) ^ 2 - 1) *
          shortPrimeMoment R p 3 2 (k - 2) j ≠ 0)
    (p a : ℕ) (hp : p.Prime) (hcp : c < p) (ha : 2 ≤ a) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  let : Fact p.Prime := ⟨hp⟩
  let n := c * p ^ a
  intro hd
  obtain ⟨hk, _, he, hnum, _⟩ :=
    cofactor_prime_power_bernoulli_admissible c p a hc hc7 hcp (by omega) hd
  have hn : 7 ≤ n :=
    hc7.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have ho : Odd n := hc.mul ((hp.odd_of_ne_two (by omega)).pow)
  have hpn : p ^ 2 ∣ n := dvd_mul_of_dvd_right (pow_dvd_pow p ha) c
  have hclass := cofactor_prime_power_fifth_exponent c p a hc7 hcp ha
  have hkc : c - 3 + 3 = c := by omega
  have hrs := hcert p hp hcp hnum
  exact not_quartic_zero_of_short_fifth_residue n p (c - 3) hn ho (by omega) hpn hk he
    (by simpa only [n, hkc] using hclass) (by simpa only [hkc] using hrs) hd

/-- The sixth-power test uses the same base exponents as the
fifth-power test, with one additional binomial term in each sum. -/
theorem square_prime_sixth_moment_short (p e : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (hemin : 6 ≤ e) (he : Even e) (hpred : ¬ p - 1 ∣ e - 4)
    (hk : 4 ≤ e % (p - 1)) (hc : 4 ≤ e / (p - 1)) :
    let R := ZMod (p ^ 6)
    let k := e % (p - 1)
    let c := e / (p - 1)
    (6 : R) * rangeMoment R (p ^ 2) e =
      6 * shortPrimeMoment R p 1 5 k c +
        (e : R) * (↑(e - 1 : ℕ) : R) * ((p : R) ^ 2 - 1) *
          shortPrimeMoment R p 3 3 (k - 2) c := by
  let R := ZMod (p ^ 6)
  let k := e % (p - 1)
  let c := e / (p - 1)
  change 4 ≤ k at hk
  change 4 ≤ c at hc
  have heq : k + c * (p - 1) = e := by
    simpa only [k, c, Nat.mul_comm c (p - 1)] using Nat.mod_add_div e (p - 1)
  have hu := scaled_prime_moment_short_period p 1 5 k c (by omega) (by omega)
  have hd := scaled_prime_moment_short_period p 3 3 (k - 2) c (by omega) (by omega)
  change (p : R) ^ 1 * rangeMoment R p (k + c * (p - 1)) = _ at hu
  change (p : R) ^ 3 * rangeMoment R p (k - 2 + c * (p - 1)) = _ at hd
  rw [pow_one, heq] at hu
  rw [show k - 2 + c * (p - 1) = e - 2 by omega] at hd
  have h := square_prime_moment_mod_sixth p e hp hemin he hpred
  change (6 : R) * rangeMoment R (p ^ 2) e = _ at h ⊢
  linear_combination h + 6 * hu +
    (e : R) * (↑(e - 1 : ℕ) : R) * ((p : R) ^ 2 - 1) * hd

/-- The cubed-prime test at ninth-power precision uses only three
moments on the prime block. -/
theorem cube_prime_moment_mod_ninth_prime_blocks (p e : ℕ) [Fact p.Prime]
    (hp : 11 ≤ p) (hmin : 8 ≤ e) (he : Even e)
    (hpred₄ : ¬ p - 1 ∣ e - 4) (hpred₆ : ¬ p - 1 ∣ e - 6) :
    let R := ZMod (p ^ 9)
    (60 : R) * rangeMoment R (p ^ 3) e =
      60 * (p : R) ^ 2 * rangeMoment R p e +
        10 * (e : R) * (↑(e - 1) : R) * (p : R) ^ 4 * ((p : R) ^ 4 - 1) *
          rangeMoment R p (e - 2) +
        4 * (e.choose 4 : R) * (p : R) ^ 6 * ((p : R) ^ 2 - 1) *
          (3 * (p : R) ^ 2 - 7) * rangeMoment R p (e - 4) := by
  let R := ZMod (p ^ 9)
  let z : ℤ := 60 * rangeMoment ℤ (p ^ 2) e -
    (60 * (p : ℤ) * rangeMoment ℤ p e +
      10 * (e : ℤ) * (↑(e - 1) : ℤ) * (p : ℤ) ^ 3 * ((p : ℤ) ^ 2 - 1) *
        rangeMoment ℤ p (e - 2) +
      4 * (e.choose 4 : ℤ) * (p : ℤ) ^ 5 * ((p : ℤ) ^ 2 - 1) *
        (3 * (p : ℤ) ^ 2 - 7) * rangeMoment ℤ p (e - 4))
  have hz : (p : ℤ) ^ 8 ∣ z := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod (p ^ 8)) z = 0
    simpa only [z, map_sub, map_pow, map_mul, map_natCast, map_add, map_one, map_ofNat,
      rangeMoment, map_sum, sub_eq_zero] using
      square_prime_moment_mod_eighth p e hp hmin he hpred₆
  have hpz : (p : ℤ) ^ 9 ∣ (p : ℤ) * z := by
    rw [show 9 = 8 + 1 by decide, pow_succ']
    exact mul_dvd_mul_left _ hz
  rw [← Nat.cast_pow] at hpz
  have hpcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpz
  change Int.castRingHom R ((p : ℤ) * z) = 0 at hpcast
  have hscaled :
      (p : R) * (60 * rangeMoment R (p ^ 2) e -
        (60 * (p : R) * rangeMoment R p e +
          10 * (e : R) * (↑(e - 1) : R) * (p : R) ^ 3 * ((p : R) ^ 2 - 1) *
            rangeMoment R p (e - 2) +
          4 * (e.choose 4 : R) * (p : R) ^ 5 * ((p : R) ^ 2 - 1) *
            (3 * (p : R) ^ 2 - 7) * rangeMoment R p (e - 4))) = 0 := by
    simpa only [z, map_sub, map_pow, map_mul, map_natCast, map_add, map_one, map_ofNat,
      rangeMoment, map_sum] using hpcast
  have h9 := cube_prime_moment_mod_ninth p e (by omega) (by omega) he hpred₄
  change (6 : R) * rangeMoment R (p ^ 3) e = _ at h9
  change (60 : R) * rangeMoment R (p ^ 3) e = _
  linear_combination 10 * h9 + hscaled


/-- Expand the three prime moments in the cubed-prime test using
only the reduced base exponents and the Fermat period. -/
theorem cube_prime_ninth_moment_short (p e : ℕ) [Fact p.Prime]
    (hp : 11 ≤ p) (hmin : 8 ≤ e) (he : Even e)
    (hpred₄ : ¬ p - 1 ∣ e - 4) (hpred₆ : ¬ p - 1 ∣ e - 6)
    (hk : 8 ≤ e % (p - 1)) (hc : 6 ≤ e / (p - 1)) :
    let R := ZMod (p ^ 9)
    let k := e % (p - 1)
    let c := e / (p - 1)
    (60 : R) * rangeMoment R (p ^ 3) e =
      60 * shortPrimeMoment R p 2 7 k c +
        10 * (e : R) * (↑(e - 1) : R) * ((p : R) ^ 4 - 1) *
          shortPrimeMoment R p 4 5 (k - 2) c +
        4 * (e.choose 4 : R) * ((p : R) ^ 2 - 1) * (3 * (p : R) ^ 2 - 7) *
          shortPrimeMoment R p 6 3 (k - 4) c := by
  let R := ZMod (p ^ 9)
  let k := e % (p - 1)
  let c := e / (p - 1)
  change 8 ≤ k at hk
  change 6 ≤ c at hc
  have heq : k + c * (p - 1) = e := by
    simpa only [k, c, Nat.mul_comm c (p - 1)] using Nat.mod_add_div e (p - 1)
  have hu := scaled_prime_moment_short_period p 2 7 k c (by omega) (by omega)
  have hm := scaled_prime_moment_short_period p 4 5 (k - 2) c (by omega) (by omega)
  have hl := scaled_prime_moment_short_period p 6 3 (k - 4) c (by omega) (by omega)
  change (p : R) ^ 2 * rangeMoment R p (k + c * (p - 1)) = _ at hu
  change (p : R) ^ 4 * rangeMoment R p (k - 2 + c * (p - 1)) = _ at hm
  change (p : R) ^ 6 * rangeMoment R p (k - 4 + c * (p - 1)) = _ at hl
  rw [heq] at hu
  rw [show k - 2 + c * (p - 1) = e - 2 by omega] at hm
  rw [show k - 4 + c * (p - 1) = e - 4 by omega] at hl
  have h := cube_prime_moment_mod_ninth_prime_blocks p e hp hmin he hpred₄ hpred₆
  change (60 : R) * rangeMoment R (p ^ 3) e = _ at h ⊢
  linear_combination h + 60 * hu +
    10 * (e : R) * (↑(e - 1) : R) * ((p : R) ^ 4 - 1) * hm +
    4 * (e.choose 4 : R) * ((p : R) ^ 2 - 1) * (3 * (p : R) ^ 2 - 7) * hl


end OMA.A284760
