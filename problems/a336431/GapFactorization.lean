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

theorem offset_discriminant (n k : ℤ) :
    40 * n + 9 = (10 * k - 3) ^ 2 + 40 * (n - offset k) := by
  have h := congrArg (fun z : ℤ => 20 * z) (twice_offset k)
  linarith only [h]

theorem offset_discriminant_isSquare {p : ℕ} {n k : ℤ}
    (hm : (p : ℤ) ∣ n - offset k) : IsSquare ((40 * n + 9 : ℤ) : ZMod p) := by
  refine ⟨((10 * k - 3 : ℤ) : ZMod p), ?_⟩
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (offset_discriminant n k)
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm
  simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul, hz, mul_zero, add_zero, pow_two] using h

theorem ramified_dvd_difference {p : ℕ} [Fact p.Prime] {n k : ℤ}
    (h40 : (40 : ZMod p) ≠ 0) (hD : (p : ℤ) ∣ 40 * n + 9) :
    (p : ℤ) ∣ n - offset k ↔ (p : ℤ) ∣ 10 * k - 3 := by
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (offset_discriminant n k)
  have hD' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
  rw [hD', Int.cast_add, Int.cast_pow, Int.cast_mul] at h
  norm_num at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hm
    push_cast at hm ⊢
    rw [hm, mul_zero, add_zero] at h
    simpa [pow_two] using h.symm
  · intro hk
    push_cast at hk ⊢
    rw [hk, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h40

theorem ramified_square_not_dvd_difference {p : ℕ} [Fact p.Prime] {n k : ℤ}
    (h40 : (40 : ZMod p) ≠ 0) (hD : (p : ℤ) ∣ 40 * n + 9)
    (hs : Squarefree (40 * n + 9)) : ¬ (p : ℤ) ^ 2 ∣ n - offset k := by
  intro hm
  have hk := (ramified_dvd_difference (k := k) h40 hD).mp
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hm)
  have hD2 : (p : ℤ) ^ 2 ∣ 40 * n + 9 := by
    rw [offset_discriminant n k]
    exact dvd_add (pow_dvd_pow_of_dvd hk _) (dvd_mul_of_dvd_right hm _)
  have hu := hs (p : ℤ) (by simpa [pow_two] using hD2)
  have hp := (Fact.out : p.Prime).two_le
  rw [Int.isUnit_iff] at hu
  omega

theorem twice_difference (k l : ℤ) :
    2 * (offset k - offset l) = (k - l) * (5 * (k + l) - 3) := by
  rw [mul_sub, twice_offset, twice_offset]
  ring

/-- A prime other than five cannot divide three differences on an interval
shorter than the prime. -/
theorem not_three_prime_divisible_differences {p : ℕ} [Fact p.Prime] {n a b c : ℤ}
    (h5 : (5 : ZMod p) ≠ 0) (hab : a < b) (hbc : b < c) (hwidth : c - a < (p : ℤ))
    (ha : (p : ℤ) ∣ n - offset a) (hb : (p : ℤ) ∣ n - offset b)
    (hc : (p : ℤ) ∣ n - offset c) : False := by
  have reflect {x y : ℤ} (hxy : x < y) (hyx : y - x < (p : ℤ))
      (hx : (p : ℤ) ∣ n - offset x) (hy : (p : ℤ) ∣ n - offset y) :
      5 * ((x : ZMod p) + (y : ZMod p)) - 3 = 0 := by
    have hd := dvd_sub hx hy
    have hdiff : (n - offset x) - (n - offset y) = offset y - offset x := by ring
    rw [hdiff] at hd
    have hm : (p : ℤ) ∣ (y - x) * (5 * (y + x) - 3) := by
      rw [← twice_difference]
      exact dvd_mul_of_dvd_right hd _
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm
    push_cast at hz
    rcases mul_eq_zero.mp hz with h | h
    · have hdiv : (p : ℤ) ∣ y - x :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa only [Int.cast_sub] using h)
      have hzero := Int.eq_zero_of_abs_lt_dvd hdiv (by rwa [abs_of_pos (sub_pos.mpr hxy)])
      omega
    · simpa only [add_comm] using h
  have h₁ := reflect hab (by omega) ha hb
  have h₂ := reflect (hab.trans hbc) hwidth ha hc
  have hz : (5 : ZMod p) * ((c : ZMod p) - (b : ZMod p)) = 0 := by
    linear_combination h₂ - h₁
  have hdiv : (p : ℤ) ∣ c - b :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by simpa only [Int.cast_sub] using (mul_eq_zero.mp hz).resolve_left h5)
  have hzero := Int.eq_zero_of_abs_lt_dvd hdiv (by rw [abs_of_pos (sub_pos.mpr hbc)]; omega)
  omega

theorem offset_even_shift (k m : ℤ) :
    offset (k + 2 * m) - offset k ≡ m [ZMOD 2 * m] := by
  apply Int.modEq_iff_dvd.mpr
  use 2 - 5 * k - 5 * m
  have h := twice_difference (k + 2 * m) k
  ring_nf at h ⊢
  linarith

theorem offset_two_power_shift (k : ℤ) (b : ℕ) :
    offset (k + 2 ^ (b + 1)) - offset k ≡ (2 : ℤ) ^ b [ZMOD 2 ^ (b + 1)] := by
  simpa [pow_succ, mul_comm] using offset_even_shift k ((2 : ℤ) ^ b)

theorem offset_sub_even_shift (k m : ℤ) :
    offset (k - 2 * m) ≡ offset k + m [ZMOD 2 * m] := by
  apply Int.modEq_iff_dvd.mpr
  use 5 * k - 5 * m - 1
  have h := twice_difference (k - 2 * m) k
  ring_nf at h ⊢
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

private theorem offset_bounds_of_centered (M k : ℤ)
    (hlo : -M ≤ k) (hhi : k < M) :
    0 ≤ offset k ∧ 2 * offset k ≤ 5 * M ^ 2 + 3 * M := by
  constructor
  · have hNonnegative : 0 ≤ k * (5 * k - 3) := by
      rcases le_or_gt k 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg h.le (by omega)
    rw [← twice_offset] at hNonnegative
    omega
  · rw [twice_offset]
    have hSquare : 0 ≤ (M - k) * (M + k) :=
      mul_nonneg (by omega) (by omega)
    nlinarith

theorem offset_bounded_lift_with_parity (b : ℕ) (r parity : ℤ) :
    ∃ k : ℤ, k % 2 = parity % 2 ∧ offset k ≡ r [ZMOD 2 ^ b] ∧
      0 ≤ offset k ∧ 2 * offset k ≤ 5 * ((2 : ℤ) ^ b) ^ 2 + 3 * 2 ^ b := by
  obtain ⟨k, hlo, hhi, hp, hr⟩ := offset_centered_lift_with_parity b r parity
  exact ⟨k, hp, hr, offset_bounds_of_centered _ _ hlo hhi⟩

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

theorem offset_surjective_mod_five_pow (b : ℕ) (r : ℤ) :
    ∃ k : ℤ, offset k ≡ r [ZMOD 5 ^ b] := by
  let m : ℕ := 5 ^ b
  have hm : 0 < (m : ℤ) := by dsimp [m]; positivity
  let residue (x : ℤ) : Fin m :=
    ⟨(x % m).toNat, by
      have h := Int.emod_lt_of_pos x hm
      omega⟩
  let f (k : Fin m) : Fin m := residue (offset k.val)
  have hInjective : Function.Injective f := by
    intro k l he
    have hVal := congrArg Fin.val he
    change (offset k.val % m).toNat = (offset l.val % m).toNat at hVal
    have h₁ := Int.emod_nonneg (offset k.val) hm.ne'
    have h₂ := Int.emod_nonneg (offset l.val) hm.ne'
    have hOffset : offset k.val ≡ offset l.val [ZMOD 5 ^ b] := by
      change offset k.val % (m : ℤ) = offset l.val % (m : ℤ)
      omega
    have hIndex := (offset_mod_five_pow_iff b k.val l.val).mp hOffset
    change (k.val : ℤ) % (m : ℤ) = (l.val : ℤ) % (m : ℤ) at hIndex
    apply Fin.ext
    have hkl := k.isLt
    have hll := l.isLt
    rw [Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)] at hIndex
    omega
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hInjective (residue r)
  have hVal := congrArg Fin.val hk
  change (offset k.val % m).toNat = (r % m).toNat at hVal
  refine ⟨k.val, ?_⟩
  change offset k.val % (m : ℤ) = r % (m : ℤ)
  have h₁ := Int.emod_nonneg (offset k.val) hm.ne'
  have h₂ := Int.emod_nonneg r hm.ne'
  omega

private theorem coprime_int_residue_lift (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) (x y : ℤ) :
    ∃ k : ℤ, k ≡ x [ZMOD m] ∧ k ≡ y [ZMOD n] := by
  let x' := (x % m).toNat
  let y' := (y % n).toNat
  have hx : (x' : ℤ) ≡ x [ZMOD m] := by
    have h := Int.emod_nonneg x (by omega : (m : ℤ) ≠ 0)
    change ((x' : ℤ) % m) = x % m
    dsimp [x']
    rw [Int.toNat_of_nonneg h, Int.emod_emod]
  have hy : (y' : ℤ) ≡ y [ZMOD n] := by
    have h := Int.emod_nonneg y (by omega : (n : ℤ) ≠ 0)
    change ((y' : ℤ) % n) = y % n
    dsimp [y']
    rw [Int.toNat_of_nonneg h, Int.emod_emod]
  obtain ⟨k, hkx, hky⟩ := Nat.chineseRemainder hc x' y'
  exact ⟨k, (Int.natCast_modEq_iff.mpr hkx).trans hx,
    (Int.natCast_modEq_iff.mpr hky).trans hy⟩

theorem offset_lift_mixed_binary_quinary (a b : ℕ) (r parity : ℤ) :
    ∃ k : ℤ, k % 2 = parity % 2 ∧ offset k ≡ r [ZMOD 2 ^ a * 5 ^ b] := by
  obtain ⟨x, hxParity, hx⟩ := offset_lift_with_parity a r parity
  obtain ⟨y, hy⟩ := offset_surjective_mod_five_pow b r
  have hBase : Nat.Coprime 2 5 := by decide
  obtain ⟨k, hkx, hky⟩ := coprime_int_residue_lift (2 ^ (a+1)) (5 ^ b)
    (by positivity) (by positivity) ((hBase.pow_left _).pow_right _) x y
  push_cast at hkx hky
  have hEven : (2 : ℤ) ∣ 2 ^ (a+1) := by
    rw [pow_succ]
    exact dvd_mul_left _ _
  have hParity := hkx.of_dvd hEven
  change k % 2 = x % 2 at hParity
  refine ⟨k, hParity.trans hxParity, ?_⟩
  apply (Int.modEq_and_modEq_iff_modEq_mul ?_).mp
  · exact ⟨((offset_mod_two_pow_iff a k x).mpr (Or.inl hkx)).trans hx,
      ((offset_mod_five_pow_iff b k y).mpr hky).trans hy⟩
  · simpa [Int.natAbs_pow] using (hBase.pow_left a).pow_right b

theorem offset_lift_mixed_binary_quinary_unique (a b : ℕ) (r parity : ℤ) :
    ∃ k : ℤ, k % 2 = parity % 2 ∧ offset k ≡ r [ZMOD 2 ^ a * 5 ^ b] ∧
      ∀ l : ℤ, l % 2 = parity % 2 → offset l ≡ r [ZMOD 2 ^ a * 5 ^ b] →
        k ≡ l [ZMOD 2 ^ (a+1) * 5 ^ b] := by
  obtain ⟨k, hkParity, hk⟩ := offset_lift_mixed_binary_quinary a b r parity
  refine ⟨k, hkParity, hk, ?_⟩
  intro l hlParity hl
  have h := hk.trans hl.symm
  have hTwo := h.of_dvd (dvd_mul_right ((2 : ℤ) ^ a) (5 ^ b))
  have hFive := (offset_mod_five_pow_iff b k l).mp
    (h.of_dvd (dvd_mul_left ((5 : ℤ) ^ b) (2 ^ a)))
  have hIndex : k ≡ l [ZMOD 2 ^ (a+1)] := by
    rcases (offset_mod_two_pow_iff a k l).mp hTwo with hDirect | hReflect
    · exact hDirect
    · have hEven : (2 : ℤ) ∣ 2 ^ (a+1) := by
        rw [pow_succ]
        exact dvd_mul_left _ _
      have hOdd := hReflect.of_dvd hEven
      change (5 * (k + l)) % 2 = 3 % 2 at hOdd
      omega
  have hBase : Nat.Coprime 2 5 := by decide
  apply (Int.modEq_and_modEq_iff_modEq_mul ?_).mp ⟨hIndex, hFive⟩
  simpa [Int.natAbs_pow] using (hBase.pow_left (a+1)).pow_right b

theorem offset_bounded_mixed_lift (a b : ℕ) (r parity : ℤ) :
    let M : ℤ := 2 ^ a * 5 ^ b
    ∃ k : ℤ, k % 2 = parity % 2 ∧ offset k ≡ r [ZMOD M] ∧
      0 ≤ offset k ∧ 2 * offset k ≤ 5 * M ^ 2 + 3 * M := by
  let M : ℤ := 2 ^ a * 5 ^ b
  let period : ℤ := 2 * M
  obtain ⟨k, hkParity, hk⟩ := offset_lift_mixed_binary_quinary a b r parity
  let l := (k + M) % period - M
  have hPos : 0 < M := by dsimp [M]; positivity
  have hPerPos : 0 < period := by dsimp [period]; omega
  have hSame : l ≡ k [ZMOD period] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(k + M) / period, ?_⟩
    have h := Int.emod_add_mul_ediv (k + M) period
    dsimp [l]
    omega
  have hTwo : (2 : ℤ) ^ (a+1) ∣ period := by
    use 5 ^ b
    dsimp [period, M]
    rw [pow_succ]
    ring
  have hFive : (5 : ℤ) ^ b ∣ period := by
    use 2 * 2 ^ a
    dsimp [period, M]
    ring
  have hBinary := (offset_mod_two_pow_iff a l k).mpr (Or.inl (hSame.of_dvd hTwo))
  have hQuinary := (offset_mod_five_pow_iff b l k).mpr (hSame.of_dvd hFive)
  have hc : ((2 : ℤ) ^ a).natAbs.Coprime ((5 : ℤ) ^ b).natAbs := by
    have hBase : Nat.Coprime 2 5 := by decide
    simpa [Int.natAbs_pow] using (hBase.pow_left a).pow_right b
  have hOffset := (Int.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hBinary, hQuinary⟩
  have hParity := hSame.of_dvd (show (2 : ℤ) ∣ period by exact ⟨M, rfl⟩)
  have hLower := Int.emod_nonneg (k + M) hPerPos.ne'
  have hUpper := Int.emod_lt_of_pos (k + M) hPerPos
  change l % 2 = k % 2 at hParity
  refine ⟨l, hParity.trans hkParity, hOffset.trans hk, offset_bounds_of_centered M l ?_ ?_⟩
  · dsimp only [l]
    omega
  · dsimp only [l, period] at hUpper ⊢
    omega

theorem offset_injective : Function.Injective offset := by
  intro k l he
  have h := twice_difference k l
  rw [he, sub_self, mul_zero] at h
  rcases mul_eq_zero.mp h.symm with h | h <;> omega

theorem two_positive_mixed_multiples (a b : ℕ) (n : ℤ)
    (hn : 5 * ((2 : ℤ) ^ a * 5 ^ b) ^ 2 + 3 * (2 ^ a * 5 ^ b) < 2 * n) :
    let M : ℤ := 2 ^ a * 5 ^ b
    ∃ k l : ℤ, offset k ≠ offset l ∧
      0 < n - offset k ∧ 0 < n - offset l ∧
      M ∣ n - offset k ∧ M ∣ n - offset l := by
  obtain ⟨k, hkParity, hkResidue, _, hkBound⟩ := offset_bounded_mixed_lift a b n 0
  obtain ⟨l, hlParity, hlResidue, _, hlBound⟩ := offset_bounded_mixed_lift a b n 1
  refine ⟨k, l, ?_, by omega, by omega,
    Int.modEq_iff_dvd.mp hkResidue, Int.modEq_iff_dvd.mp hlResidue⟩
  intro he
  have h := offset_injective he
  omega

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
