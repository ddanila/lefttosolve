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

/-- The suffix length minus its number of multiples of an endpoint prime
is divisible by that prime when its predecessor divides the exponent. -/
theorem prime_dvd_suffix_nonmultiples {p n N k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hpN : p ∣ N) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    p ∣ (N - k) - (N - k) / p := by
  classical
  have hNz : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  have hzero : (∑ i ∈ Ico k N, (i : ZMod p) ^ n) = 0 := by
    have hcast := congrArg (fun x : ℕ => (x : ZMod p)) he
    simpa only [Nat.cast_sum, Nat.cast_pow, hNz, zero_pow hn.ne'] using hcast
  have hinterval : Ico 1 (N + 1 - k) = Ioc 0 (N - k) := by
    ext j
    simp only [mem_Ico, mem_Ioc]
    omega
  have hreflect := sum_Ico_reflect (fun j : ℕ => if p ∣ j then (0 : ZMod p) else 1)
    k (m := N) (n := N) (by omega)
  rw [show N + 1 - N = 1 by omega, hinterval] at hreflect
  have hpowers : (∑ i ∈ Ico k N, (i : ZMod p) ^ n) =
      ∑ i ∈ Ico k N, (if p ∣ N - i then (0 : ZMod p) else 1) := by
    apply sum_congr rfl
    intro i hi
    have hcast : ((N - i : ℕ) : ZMod p) = -(i : ZMod p) := by
      rw [Nat.cast_sub (mem_Ico.mp hi).2.le, hNz, zero_sub]
    have hiff : p ∣ N - i ↔ (i : ZMod p) = 0 := by
      rw [← ZMod.natCast_eq_zero_iff, hcast, neg_eq_zero]
    by_cases h : p ∣ N - i
    · simp [h, hiff.mp h, hn.ne']
    · rw [if_neg h]
      exact fermat_power hp hd (fun hi => h (hiff.mpr ((ZMod.natCast_eq_zero_iff i p).mpr hi)))
  have hcard : #{j ∈ Ioc 0 (N - k) | ¬ p ∣ j} = (N - k) - (N - k) / p := by
    have h := card_filter_add_card_filter_not (s := Ioc 0 (N - k)) (p := fun j => p ∣ j)
    rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at h
    omega
  have hsum : (∑ j ∈ Ioc 0 (N - k), (if p ∣ j then (0 : ZMod p) else 1)) =
      (((N - k) - (N - k) / p : ℕ) : ZMod p) := by
    rw [← hcard]
    calc
      _ = ∑ _j ∈ (Ioc 0 (N - k)).filter (fun j => ¬ p ∣ j), (1 : ZMod p) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases h : p ∣ j <;> simp [h]
      _ = _ := by simp
  rw [hpowers, hreflect, hsum] at hzero
  exact (ZMod.natCast_eq_zero_iff _ _).mp hzero

/-- If the predecessor of an endpoint prime divides the exponent, a matching
suffix must contain strictly more terms than that prime. -/
theorem prime_lt_suffix_length {p n N k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hpN : p ∣ N) (hkN : k + 2 ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : p < N - k := by
  have h := prime_dvd_suffix_nonmultiples hp hn hd hpN (by omega) he
  by_contra! hle
  by_cases hlt : N - k < p
  · rw [Nat.div_eq_of_lt hlt, Nat.sub_zero] at h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) h)
  · have heq : N - k = p := by omega
    rw [heq, Nat.div_self hp.pos] at h
    have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) h
    omega

/-- An even-exponent witness whose endpoint is divisible by three has
suffix length congruent to zero, four or eight modulo nine. -/
theorem suffix_length_mod_nine {n N k : ℕ} (hn : 0 < n) (heven : Even n)
    (hN : 3 ∣ N) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (N - k) % 9 = 0 ∨ (N - k) % 9 = 4 ∨ (N - k) % 9 = 8 := by
  have hd : 3 - 1 ∣ n := heven.two_dvd
  have h := Nat.dvd_iff_mod_eq_zero.mp
    (prime_dvd_suffix_nonmultiples (by decide : Nat.Prime 3) hn hd hN hkN he)
  generalize N - k = L at h ⊢
  have hr := Nat.mod_lt L (by decide : 0 < 3)
  have hq := Nat.mod_lt (L / 3) (by decide : 0 < 3)
  have hdecomp : L = 9 * (L / 3 / 3) + 3 * (L / 3 % 3) + L % 3 := by
    have := Nat.mod_add_div L 3
    have := Nat.mod_add_div (L / 3) 3
    omega
  have hres : L % 9 = 3 * (L / 3 % 3) + L % 3 := by omega
  have hsum : L - L / 3 = 6 * (L / 3 / 3) + (2 * (L / 3 % 3) + L % 3) := by
    have := Nat.mod_add_div (L / 3) 3
    omega
  have hz : (6 * (L / 3 / 3)) % 3 = 0 := by omega
  rw [hsum, Nat.add_mod, hz, zero_add, Nat.mod_mod] at h
  rw [hres]
  generalize L % 3 = r at hr h ⊢
  generalize L / 3 % 3 = q at hq h ⊢
  interval_cases r <;> interval_cases q <;> norm_num at h <;> norm_num

/-- A prime right endpoint cannot be one more than a divisor of the
exponent. -/
theorem prime_endpoint_pred_not_dvd {n N k : ℕ} (hN : N.Prime) (hn : 0 < n)
    (hkN : k + 2 ≤ N) (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ¬ N - 1 ∣ n := by
  intro hd
  have := prime_lt_suffix_length hN hn hd (dvd_refl N) hkN he
  omega

end A230718
