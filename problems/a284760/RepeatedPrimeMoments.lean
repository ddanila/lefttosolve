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

end OMA.A284760
