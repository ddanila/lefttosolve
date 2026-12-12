import Mathlib

/-! A lower bound on witness length from primes dividing the endpoint. -/

open Finset

namespace A230718

private theorem fermat_power {p n i : ℕ} (hp : p.Prime) (hd : p - 1 ∣ n)
    (hi : ¬ p ∣ i) : (i : ZMod p) ^ n = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (i : ZMod p) ≠ 0 := fun h => hi ((ZMod.natCast_eq_zero_iff i p).mp h)
  obtain ⟨a, ha⟩ := hd
  rw [ha, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow]

/-- If the predecessor of an endpoint prime divides the exponent, a matching
suffix must contain strictly more terms than that prime. -/
theorem prime_lt_suffix_length {p n N k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hpN : p ∣ N) (hkN : k + 2 ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : p < N - k := by
  classical
  by_contra! hlen
  have hk : N - p ≤ k := by omega
  have hno (i : ℕ) (hlo : N - p < i) (hhi : i < N) : ¬ p ∣ i := by
    intro hi
    have := Nat.le_of_dvd (by omega : 0 < N - i) (Nat.dvd_sub hpN hi)
    omega
  have hzero : (∑ i ∈ Ico k N, (i : ZMod p) ^ n) = 0 := by
    have hcast := congrArg (fun x : ℕ => (x : ZMod p)) he
    simpa only [Nat.cast_sum, Nat.cast_pow, (ZMod.natCast_eq_zero_iff N p).mpr hpN,
      zero_pow hn.ne'] using hcast
  have hcount {a : ℕ} (ha : N - p < a) :
      (∑ i ∈ Ico a N, (i : ZMod p) ^ n) = ((N - a : ℕ) : ZMod p) := by
    trans ∑ _i ∈ Ico a N, (1 : ZMod p)
    · apply sum_congr rfl
      intro i hi
      obtain ⟨hil, hir⟩ := mem_Ico.mp hi
      exact fermat_power hp hd (hno i (ha.trans_le hil) hir)
    · simp [Nat.card_Ico]
  by_cases h : N - p < k
  · have hdiv := (ZMod.natCast_eq_zero_iff (N - k) p).mp ((hcount h).symm.trans hzero)
    have := Nat.le_of_dvd (by omega : 0 < N - k) hdiv
    omega
  · have hkp : k = N - p := by omega
    have hpK : p ∣ k := hkp ▸ Nat.dvd_sub hpN (dvd_refl p)
    rw [sum_eq_sum_Ico_succ_bot (by omega : k < N),
      (ZMod.natCast_eq_zero_iff k p).mpr hpK, zero_pow hn.ne', zero_add,
      hcount (a := k + 1) (by omega)] at hzero
    have hdiv := (ZMod.natCast_eq_zero_iff (N - (k + 1)) p).mp hzero
    have := Nat.le_of_dvd (by omega : 0 < N - (k + 1)) hdiv
    omega

/-- A prime right endpoint cannot be one more than a divisor of the
exponent. -/
theorem prime_endpoint_pred_not_dvd {n N k : ℕ} (hN : N.Prime) (hn : 0 < n)
    (hkN : k + 2 ≤ N) (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ¬ N - 1 ∣ n := by
  intro hd
  have := prime_lt_suffix_length hN hn hd (dvd_refl N) hkN he
  omega

end A230718
