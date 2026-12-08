import Mathlib

namespace Heptagonal

def offset (k : ℤ) : ℤ := k * (5 * k - 3) / 2

theorem twice_offset (k : ℤ) : 2 * offset k = k * (5 * k - 3) := by
  have he : k * (5 * k - 3) % 2 = 0 := by
    rw [Int.mul_emod, Int.sub_emod, Int.mul_emod 5]
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk with h | h <;> simp [h]
  unfold offset
  omega

theorem twice_difference (k l : ℤ) :
    2 * (offset k - offset l) = (k - l) * (5 * (k + l) - 3) := by
  rw [mul_sub, twice_offset, twice_offset]
  ring

theorem offset_two_power_shift (k : ℤ) (b : ℕ) :
    offset (k + 2 ^ (b + 1)) - offset k ≡ (2 : ℤ) ^ b [ZMOD 2 ^ (b + 1)] := by
  have h := twice_difference (k + 2 ^ (b + 1)) k
  rw [pow_succ] at h ⊢
  ring_nf at h
  have hEq : offset (k + 2 ^ b * 2) - offset k - 2 ^ b =
      (2 ^ b * 2) * (5 * k + 5 * 2 ^ b - 2) := by
    ring_nf
    linarith
  apply Int.modEq_iff_dvd.mpr
  use -(5 * k + 5 * 2 ^ b - 2)
  linarith

theorem offset_lift_with_parity (b : ℕ) (r parity : ℤ) :
    ∃ k : ℤ, k % 2 = parity % 2 ∧ offset k ≡ r [ZMOD 2 ^ b] := by
  induction b with
  | zero =>
    exact ⟨parity, rfl, by simp [Int.ModEq]⟩
  | succ b ih =>
    obtain ⟨k, hkParity, hk⟩ := ih
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hk
    by_cases h : t % 2 = 0
    · refine ⟨k, hkParity, Int.modEq_iff_dvd.mpr ⟨t / 2, ?_⟩⟩
      rw [pow_succ, ht, mul_assoc]
      congr 1
      omega
    · obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp (offset_two_power_shift k b)
      refine ⟨k + 2 ^ (b + 1), ?_, Int.modEq_iff_dvd.mpr ⟨t / 2 + u, ?_⟩⟩
      · rw [pow_succ]
        omega
      · have hOdd : t = 2 * (t / 2) + 1 := by omega
        rw [hOdd] at ht
        rw [pow_succ] at hu ⊢
        linear_combination ht + hu

theorem offset_surjective_mod_two_pow (b : ℕ) (r : ℤ) :
    ∃ k : ℤ, offset k ≡ r [ZMOD 2 ^ b] := by
  obtain ⟨k, _, hk⟩ := offset_lift_with_parity b r 0
  exact ⟨k, hk⟩

private theorem prime_pow_dvd_right_of_coprime_left (p m : ℕ) {a b : ℤ}
    (hCoprime : a.natAbs.Coprime p) (h : (p : ℤ) ^ m ∣ a * b) :
    (p : ℤ) ^ m ∣ b := by
  have hd : p ^ m ∣ a.natAbs * b.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h
  exact Int.natAbs_dvd_natAbs.mp (by simpa [Int.natAbs_pow] using
    ((hCoprime.pow_right m).symm.dvd_of_dvd_mul_left hd))

private theorem two_pow_dvd_right_of_odd_left (m : ℕ) {a b : ℤ}
    (ha : a % 2 = 1) (h : (2 : ℤ) ^ m ∣ a * b) : (2 : ℤ) ^ m ∣ b := by
  have hOdd : Odd a.natAbs := by
    refine ⟨a.natAbs / 2, ?_⟩
    omega
  exact prime_pow_dvd_right_of_coprime_left 2 m (Nat.coprime_two_right.mpr hOdd) h

theorem offset_mod_two_pow_iff (b : ℕ) (k l : ℤ) :
    (offset k ≡ offset l [ZMOD 2 ^ b]) ↔
      (k ≡ l [ZMOD 2 ^ (b + 1)]) ∨
      (5 * (k + l) ≡ 3 [ZMOD 2 ^ (b + 1)]) := by
  have hFactor : (2 : ℤ) ^ b ∣ offset k - offset l ↔
      (2 : ℤ) ^ (b + 1) ∣ (k - l) * (5 * (k + l) - 3) := by
    rw [← twice_difference, pow_succ]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, by rw [hu]; ring⟩
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
      linear_combination hu
  rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub, hFactor]
  constructor
  · intro h
    by_cases hOdd : (k - l) % 2 = 1
    · right
      rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub]
      exact two_pow_dvd_right_of_odd_left _ hOdd h
    · left
      rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub]
      have hOdd' : (5 * (k + l) - 3) % 2 = 1 := by omega
      exact two_pow_dvd_right_of_odd_left _ hOdd' (by rwa [mul_comm])
  · rintro (h | h)
    · rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub] at h
      exact dvd_mul_of_dvd_left h _
    · rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub] at h
      exact dvd_mul_of_dvd_right h _

theorem offset_lift_unique_with_parity (b : ℕ) (r parity : ℤ) :
    ∃ k : ℤ, k % 2 = parity % 2 ∧ offset k ≡ r [ZMOD 2 ^ b] ∧
      ∀ l : ℤ, l % 2 = parity % 2 → offset l ≡ r [ZMOD 2 ^ b] →
        k ≡ l [ZMOD 2 ^ (b + 1)] := by
  obtain ⟨k, hParity, hOffset⟩ := offset_lift_with_parity b r parity
  refine ⟨k, hParity, hOffset, ?_⟩
  intro l hlParity hlOffset
  rcases (offset_mod_two_pow_iff b k l).mp (hOffset.trans hlOffset.symm) with h | h
  · exact h
  · have hEven : (2 : ℤ) ∣ 2 ^ (b + 1) := by
      rw [pow_succ]
      exact dvd_mul_left _ _
    have hOdd := h.of_dvd hEven
    change (5 * (k + l)) % 2 = 3 % 2 at hOdd
    omega

theorem offset_centered_lift_with_parity (b : ℕ) (r parity : ℤ) :
    ∃ k : ℤ, -(2 : ℤ) ^ b ≤ k ∧ k < (2 : ℤ) ^ b ∧
      k % 2 = parity % 2 ∧ offset k ≡ r [ZMOD 2 ^ b] := by
  obtain ⟨k, hParity, hOffset⟩ := offset_lift_with_parity b r parity
  let half : ℤ := 2 ^ b
  let period : ℤ := 2 * half
  let l := (k + half) % period - half
  have hPos : 0 < half := by dsimp [half]; positivity
  have hPeriod : period = (2 : ℤ) ^ (b + 1) := by
    dsimp [period, half]
    rw [pow_succ, mul_comm]
  have hSame : l ≡ k [ZMOD period] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(k + half) / period, ?_⟩
    have h := Int.emod_add_mul_ediv (k + half) period
    dsimp [l]
    omega
  have hNonnegative := Int.emod_nonneg (k + half) (by omega : period ≠ 0)
  have hLess := Int.emod_lt_of_pos (k + half) (by omega : 0 < period)
  have hParity' := hSame.of_dvd (show (2 : ℤ) ∣ period by exact ⟨half, rfl⟩)
  change l % 2 = k % 2 at hParity'
  have hOffset' : offset l ≡ offset k [ZMOD 2 ^ b] := by
    apply (offset_mod_two_pow_iff b l k).mpr
    exact Or.inl (hPeriod ▸ hSame)
  refine ⟨l, ?_, ?_, hParity'.trans hParity, hOffset'.trans hOffset⟩
  · change -half ≤ l
    dsimp only [l]
    omega
  · change l < half
    dsimp only [l, period] at hLess ⊢
    omega

theorem offset_bounded_lift_with_parity (b : ℕ) (r parity : ℤ) :
    ∃ k : ℤ, k % 2 = parity % 2 ∧ offset k ≡ r [ZMOD 2 ^ b] ∧
      0 ≤ offset k ∧ 2 * offset k ≤ 5 * ((2 : ℤ) ^ b) ^ 2 + 3 * 2 ^ b := by
  obtain ⟨k, hlo, hhi, hp, hr⟩ := offset_centered_lift_with_parity b r parity
  refine ⟨k, hp, hr, ?_, ?_⟩
  · have hNonnegative : 0 ≤ k * (5 * k - 3) := by
      rcases le_or_gt k 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg h.le (by omega)
    rw [← twice_offset] at hNonnegative
    omega
  · rw [twice_offset]
    have hSquare : 0 ≤ ((2 : ℤ) ^ b - k) * (2 ^ b + k) :=
      mul_nonneg (by omega) (by omega)
    nlinarith

theorem offset_mod_five_pow_iff (b : ℕ) (k l : ℤ) :
    (offset k ≡ offset l [ZMOD 5 ^ b]) ↔ (k ≡ l [ZMOD 5 ^ b]) := by
  rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub,
      Int.modEq_iff_dvd, ← dvd_neg, neg_sub]
  constructor
  · intro h
    have hProduct := dvd_mul_of_dvd_right h (2 : ℤ)
    rw [twice_difference, mul_comm] at hProduct
    apply prime_pow_dvd_right_of_coprime_left 5 b _ hProduct
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
    intro hd
    have hz : (5 : ℤ) ∣ 5 * (l + k) - 3 := Int.natAbs_dvd_natAbs.mp hd
    obtain ⟨t, ht⟩ := hz
    omega
  · intro h
    apply prime_pow_dvd_right_of_coprime_left 5 b (a := 2) (by decide)
    rw [twice_difference]
    exact dvd_mul_of_dvd_left h _

theorem gap_iff_factors (d : ℤ) :
    (∃ k l : ℤ, offset k - offset l = d) ↔
      ∃ a s : ℤ, (s + a) % 2 = 0 ∧ a * (5 * s - 3) = 2 * d := by
  constructor
  · rintro ⟨k, l, h⟩
    refine ⟨k - l, k + l, by omega, ?_⟩
    rw [← twice_difference, h]
  · rintro ⟨a, s, hParity, hProduct⟩
    have hParity' : (s - a) % 2 = 0 := by omega
    let k := (s + a) / 2
    let l := (s - a) / 2
    have hSum : k + l = s := by dsimp [k, l]; omega
    have hDiff : k - l = a := by dsimp [k, l]; omega
    refine ⟨k, l, ?_⟩
    have h := twice_difference k l
    rw [hSum, hDiff, hProduct] at h
    omega

theorem gap_iff_signed_divisor_pair (d : ℤ) :
    (∃ k l : ℤ, offset k - offset l = d) ↔
      ∃ a b : ℤ, a * b = 2 * d ∧ b % 5 = 2 ∧ a % 2 ≠ b % 2 := by
  rw [gap_iff_factors]
  constructor
  · rintro ⟨a, s, hParity, hProduct⟩
    exact ⟨a, 5 * s - 3, hProduct, by omega, by omega⟩
  · rintro ⟨a, b, hProduct, hResidue, hParity⟩
    let s := (b + 3) / 5
    have h : 5 * s - 3 = b := by dsimp [s]; omega
    exact ⟨a, s, by omega, by rwa [h]⟩

theorem gap_of_odd_factor (d p : ℤ) (hd : p ∣ d) (hp : p % 2 = 1)
    (hResidue : p % 5 = 2 ∨ p % 5 = 3) :
    ∃ k l : ℤ, offset k - offset l = d := by
  rw [gap_iff_signed_divisor_pair]
  obtain ⟨q, rfl⟩ := hd
  rcases hResidue with h | h
  · exact ⟨2 * q, p, by ring, h, by omega⟩
  · exact ⟨-2 * q, -p, by ring, by omega, by omega⟩

theorem gap_of_even_two_exponent (r : ℕ) (q : ℤ) (hq : q % 2 = 1) :
    ∃ k l : ℤ, offset k - offset l = 2 ^ (2 * r) * q := by
  rw [gap_iff_signed_divisor_pair]
  let b : ℤ := 2 ^ (2 * r + 1)
  have hEven : b % 2 = 0 := by
    dsimp [b]
    rw [pow_succ]
    omega
  have hProduct : q * b = 2 * (2 ^ (2 * r) * q) := by
    dsimp [b]
    rw [pow_succ]
    ring
  have hMod : b ≡ (2 : ℤ) * (-1 : ℤ) ^ r [ZMOD 5] := by
    dsimp [b]
    rw [pow_succ, pow_mul, mul_comm (((2 : ℤ) ^ 2) ^ r) 2]
    exact Int.ModEq.mul (Int.ModEq.refl 2)
      (Int.ModEq.pow r (by decide : (2 : ℤ) ^ 2 ≡ -1 [ZMOD 5]))
  change b % 5 = (2 * (-1 : ℤ) ^ r) % 5 at hMod
  rcases neg_one_pow_eq_or ℤ r with hr | hr
  · rw [hr] at hMod
    exact ⟨q, b, hProduct, by omega, by omega⟩
  · rw [hr] at hMod
    exact ⟨-q, -b, by simpa using hProduct, by omega, by omega⟩

theorem gap_odd_two_exponent_iff (r : ℕ) (q : ℤ) (hq : q % 2 = 1) :
    (∃ k l : ℤ, offset k - offset l = 2 ^ (2 * r + 1) * q) ↔
      ∃ p : ℤ, p ∣ q ∧ (p % 5 = 2 ∨ p % 5 = 3) := by
  constructor
  · rw [gap_iff_signed_divisor_pair]
    rintro ⟨a, b, hProduct, hResidue, hParity⟩
    let m := 2 * r + 2
    have hProduct' : a * b = (2 : ℤ) ^ m * q := by
      rw [hProduct]
      dsimp [m]
      rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, pow_succ]
      ring
    have hNat : a.natAbs * b.natAbs = 2 ^ m * q.natAbs := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hProduct'
    by_cases hb : b % 2 = 1
    · have hOdd : Odd b.natAbs := by
        refine ⟨b.natAbs / 2, ?_⟩
        omega
      have hCop := (Nat.coprime_two_right.mpr hOdd).pow_right m
      have hd : b.natAbs ∣ 2 ^ m * q.natAbs :=
        ⟨a.natAbs, by simpa [Nat.mul_comm] using hNat.symm⟩
      exact ⟨b, Int.natAbs_dvd_natAbs.mp (hCop.dvd_of_dvd_mul_left hd), Or.inl hResidue⟩
    · have ha : a % 2 = 1 := by omega
      have hOdd : Odd a.natAbs := by
        refine ⟨a.natAbs / 2, ?_⟩
        omega
      have hCop := ((Nat.coprime_two_right.mpr hOdd).pow_right m).symm
      have hd : 2 ^ m ∣ a.natAbs * b.natAbs := ⟨q.natAbs, hNat⟩
      have hz : (2 : ℤ) ^ m ∣ b :=
        Int.natAbs_dvd_natAbs.mp (by simpa [Int.natAbs_pow] using hCop.dvd_of_dvd_mul_left hd)
      obtain ⟨t, ht⟩ := hz
      have hqEq : a * t = q := by
        apply mul_left_cancel₀ (a := (2 : ℤ) ^ m) (by positivity)
        rw [ht] at hProduct'
        simpa [mul_assoc, mul_comm, mul_left_comm] using hProduct'
      have hPow : (2 : ℤ) ^ m ≡ (-1 : ℤ) ^ (r + 1) [ZMOD 5] := by
        have hm : m = 2 * (r + 1) := by dsimp [m]; omega
        rw [hm, pow_mul]
        exact Int.ModEq.pow (r + 1) (by decide : (2 : ℤ) ^ 2 ≡ -1 [ZMOD 5])
      have hCong := hPow.mul (Int.ModEq.refl t)
      change ((2 : ℤ) ^ m * t) % 5 = ((-1 : ℤ) ^ (r + 1) * t) % 5 at hCong
      rw [← ht, hResidue] at hCong
      refine ⟨t, ⟨a, by rw [← hqEq, mul_comm]⟩, ?_⟩
      rcases neg_one_pow_eq_or ℤ (r + 1) with h | h <;> rw [h] at hCong <;> omega
  · rintro ⟨p, hp, hResidue⟩
    have hOdd : p % 2 = 1 := by
      obtain ⟨t, ht⟩ := hp
      rw [ht, Int.mul_emod] at hq
      have hCases : p % 2 = 0 ∨ p % 2 = 1 := by omega
      rcases hCases with h | h
      · simp [h] at hq
      · exact h
    exact gap_of_odd_factor _ p (dvd_mul_of_dvd_right hp _) hOdd hResidue

theorem gap_iff_even_exponent_or_odd_divisor (m : ℕ) (q : ℤ) (hq : q % 2 = 1) :
    (∃ k l : ℤ, offset k - offset l = 2 ^ m * q) ↔
      Even m ∨ ∃ p : ℤ, p ∣ q ∧ (p % 5 = 2 ∨ p % 5 = 3) := by
  rcases Nat.even_or_odd m with hEven | hOdd
  · have hGap : ∃ k l : ℤ, offset k - offset l = 2 ^ m * q := by
      obtain ⟨r, hr⟩ := hEven
      rw [show m = 2 * r by omega]
      exact gap_of_even_two_exponent r q hq
    exact ⟨fun _ => Or.inl hEven, fun _ => hGap⟩
  · obtain ⟨r, rfl⟩ := hOdd
    rw [gap_odd_two_exponent_iff r q hq]
    have hNot : ¬ Even (2 * r + 1) := by
      rintro ⟨s, hs⟩
      omega
    simp [hNot]

theorem positive_gap_iff (d : ℕ) (hd : d ≠ 0) :
    (∃ k l : ℤ, offset k - offset l = d) ↔
      ∃ (m q : ℕ), d = 2 ^ m * q ∧ Odd q ∧
        (Even m ∨ ∃ p : ℤ, p ∣ (q : ℤ) ∧ (p % 5 = 2 ∨ p % 5 = 3)) := by
  constructor
  · intro h
    obtain ⟨m, q, hOdd, he⟩ := Nat.exists_eq_two_pow_mul_odd hd
    have hq : (q : ℤ) % 2 = 1 := by
      obtain ⟨u, hu⟩ := hOdd
      omega
    refine ⟨m, q, he, hOdd, (gap_iff_even_exponent_or_odd_divisor m q hq).mp ?_⟩
    rw [he] at h
    exact_mod_cast h
  · rintro ⟨m, q, rfl, hOdd, h⟩
    have hq : (q : ℤ) % 2 = 1 := by
      obtain ⟨u, hu⟩ := hOdd
      omega
    exact_mod_cast (gap_iff_even_exponent_or_odd_divisor m q hq).mpr h

private theorem prime_factor_of_residue (n : ℕ) (h : n % 5 = 2 ∨ n % 5 = 3) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ (p % 5 = 2 ∨ p % 5 = 3) := by
  induction n using Nat.recOnMul with
  | zero => norm_num at h
  | one => norm_num at h
  | prime p hp => exact ⟨p, hp, dvd_rfl, h⟩
  | mul a b ha hb =>
    by_cases hA : a % 5 = 2 ∨ a % 5 = 3
    · obtain ⟨p, hp, hd, hm⟩ := ha hA
      exact ⟨p, hp, dvd_mul_of_dvd_left hd b, hm⟩
    by_cases hB : b % 5 = 2 ∨ b % 5 = 3
    · obtain ⟨p, hp, hd, hm⟩ := hb hB
      exact ⟨p, hp, dvd_mul_of_dvd_right hd a, hm⟩
    have hA' : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 4 := by omega
    have hB' : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 4 := by omega
    rw [Nat.mul_mod] at h
    rcases hA' with h0 | h1 | h4 <;> rcases hB' with h0' | h1' | h4' <;>
      simp_all

private theorem residue_divisor_iff_prime (q : ℕ) :
    (∃ p : ℤ, p ∣ (q : ℤ) ∧ (p % 5 = 2 ∨ p % 5 = 3)) ↔
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ q ∧ (p % 5 = 2 ∨ p % 5 = 3) := by
  constructor
  · rintro ⟨p, hd, hm⟩
    have hAbs : p.natAbs % 5 = 2 ∨ p.natAbs % 5 = 3 := by omega
    obtain ⟨s, hs, hd', hm'⟩ := prime_factor_of_residue p.natAbs hAbs
    exact ⟨s, hs, hd'.trans (Int.natAbs_dvd_natAbs.mpr hd), hm'⟩
  · rintro ⟨p, _, hd, hm⟩
    exact ⟨p, by exact_mod_cast hd, by exact_mod_cast hm⟩

theorem positive_gap_iff_prime_factor (d : ℕ) (hd : d ≠ 0) :
    (∃ k l : ℤ, offset k - offset l = d) ↔
      ∃ (m q : ℕ), d = 2 ^ m * q ∧ Odd q ∧
        (Even m ∨ ∃ p : ℕ, Nat.Prime p ∧ p ∣ q ∧ (p % 5 = 2 ∨ p % 5 = 3)) := by
  simp only [positive_gap_iff d hd, residue_divisor_iff_prime]

theorem no_gap_odd_two_power_mul_five_pow (r j : ℕ) :
    ¬ ∃ k l : ℤ, offset k - offset l = 2 ^ (2 * r + 1) * 5 ^ j := by
  have hOdd := Int.ModEq.pow j (by decide : (5 : ℤ) ≡ 1 [ZMOD 2])
  change (5 : ℤ) ^ j % 2 = 1 ^ j % 2 at hOdd
  simp at hOdd
  rw [gap_odd_two_exponent_iff r (5 ^ j) hOdd]
  rintro ⟨p, hp, hn⟩
  have hd : p.natAbs ∣ 5 ^ j := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hp
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hd
  cases k with
  | zero =>
    simp at hk
    rcases Int.natAbs_eq_iff.mp hk with rfl | rfl <;> norm_num at hn
  | succ k =>
    have h₅ : (5 : ℤ) ∣ p := Int.natAbs_dvd_natAbs.mp (by rw [hk, pow_succ]; exact dvd_mul_left _ _)
    obtain ⟨x, hx⟩ := h₅
    omega

theorem no_gap_two_mul_five_pow (j : ℕ) :
    ¬ ∃ k l : ℤ, offset k - offset l = 2 * 5 ^ j := by
  simpa using no_gap_odd_two_power_mul_five_pow 0 j

end Heptagonal
