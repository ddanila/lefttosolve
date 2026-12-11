import Mathlib

namespace A064097

/-- A prime chain of the form `2^j * (q+1) - 1` forces the modulus to divide
`q+1` if 2 is primitive and the chain spans two full periods. One period
suffices when the chain starts above the modulus. -/
theorem dvd_chain_start {q p length : ℕ} (hp : p.Prime)
    (hroot : IsPrimitiveRoot (2 : ZMod p) (p - 1))
    (hchain : ∀ j < length, (2 ^ j * (q + 1) - 1).Prime)
    (hspan : (p < q ∧ p - 1 ≤ length) ∨ 2 * (p - 1) ≤ length) : p ∣ q + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  let : NeZero (p - 1) := ⟨hpos.ne'⟩
  by_contra hn
  have hz : ((q + 1 : ℕ) : ZMod p) ≠ 0 := by
    exact fun h => hn ((ZMod.natCast_eq_zero_iff (q + 1) p).mp h)
  obtain ⟨j, hj, hjpow⟩ := hroot.eq_pow_of_pow_eq_one
    (ZMod.pow_card_sub_one_eq_one (inv_ne_zero hz))
  have hterm (i : ℕ) (hi : i < length)
      (hiPow : (2 : ZMod p) ^ i = ((q + 1 : ℕ) : ZMod p)⁻¹) :
      2 ^ i * (q + 1) - 1 = p := by
    have hmul : (2 : ZMod p) ^ i * ((q + 1 : ℕ) : ZMod p) = 1 := by
      rw [hiPow, inv_mul_cancel₀ hz]
    have hpos : 0 < 2 ^ i * (q + 1) := by positivity
    have heq : 2 ^ i * (q + 1) - 1 + 1 = 2 ^ i * (q + 1) :=
      Nat.sub_add_cancel (by omega)
    have hcast : ((2 ^ i * (q + 1) - 1 : ℕ) : ZMod p) + 1 = 0 + 1 := by
      have h := congrArg (fun n : ℕ => (n : ZMod p)) heq
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
      rw [h, zero_add]
      simpa only [Nat.cast_add, Nat.cast_one] using hmul
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp (add_right_cancel hcast)
    exact ((Nat.dvd_prime (hchain i hi)).mp hdiv).resolve_left hp.ne_one |>.symm
  rcases hspan with ⟨hq, hlen⟩ | hlen
  · have hqle : q ≤ 2 ^ j * (q + 1) - 1 := by
      have := Nat.le_mul_of_pos_left (q + 1) (show 0 < 2 ^ j by positivity)
      omega
    have he := hterm j (by omega) hjpow
    omega
  · have hfirst := hterm j (by omega) hjpow
    have hlater : (2 : ZMod p) ^ (j + (p - 1)) = ((q + 1 : ℕ) : ZMod p)⁻¹ := by
      rw [pow_add, hroot.pow_eq_one, mul_one, hjpow]
    have hsecond := hterm (j + (p - 1)) (by omega) hlater
    have hlt : 2 ^ j < 2 ^ (j + (p - 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hlt' := Nat.mul_lt_mul_of_pos_right hlt (show 0 < q + 1 by omega)
    omega


/-- The distinct primitive-root moduli can be combined into one divisor. -/
theorem prod_dvd_chain_start {q length : ℕ} (moduli : Finset ℕ)
    (hchain : ∀ j < length, (2 ^ j * (q + 1) - 1).Prime)
    (hmoduli : ∀ p ∈ moduli, p.Prime ∧ IsPrimitiveRoot (2 : ZMod p) (p - 1) ∧
      ((p < q ∧ p - 1 ≤ length) ∨ 2 * (p - 1) ≤ length)) :
    (∏ p ∈ moduli, p) ∣ q + 1 := by
  have hsub : moduli ⊆ (q + 1).primeFactors := by
    intro p hp
    obtain ⟨hprime, hroot, hspan⟩ := hmoduli p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, dvd_chain_start hprime hroot hchain hspan,
      Nat.succ_ne_zero q⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)

#print axioms prod_dvd_chain_start

end A064097
