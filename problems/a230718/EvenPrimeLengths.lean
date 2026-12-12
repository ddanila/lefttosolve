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

private theorem prime_prefix_count {p n m : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hm : 0 < m) :
    (∑ i ∈ Ico 1 m, (i : ZMod p) ^ n) = (((m - 1) - (m - 1) / p : ℕ) : ZMod p) := by
  classical
  have hinterval : Ico 1 m = Ioc 0 (m - 1) := by
    ext i
    simp only [mem_Ico, mem_Ioc]
    omega
  rw [hinterval]
  have hcard := card_filter_add_card_filter_not
    (s := Ioc 0 (m - 1)) (p := fun i => p ∣ i)
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at hcard
  rw [show (m - 1) - (m - 1) / p = #{i ∈ Ioc 0 (m - 1) | ¬ p ∣ i} by omega]
  calc
    _ = ∑ _i ∈ (Ioc 0 (m - 1)).filter (fun i => ¬ p ∣ i), (1 : ZMod p) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : p ∣ i
      · simp [hi, (ZMod.natCast_eq_zero_iff i p).mpr hi, hn.ne']
      · simpa [hi] using fermat_power hp hd hi
    _ = _ := by simp

/-- For any prime whose predecessor divides the exponent, the difference
between the prefix counts is congruent to the contribution of the endpoint. -/
theorem prime_prefix_congruence {p n N k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ((N - 1) - (N - 1) / p) ≡ ((k - 1) - (k - 1) / p) + (if p ∣ N then 0 else 1)
      [MOD p] := by
  have hcast : (∑ i ∈ Ico k N, (i : ZMod p) ^ n) = (N : ZMod p) ^ n := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using congrArg (fun x : ℕ => (x : ZMod p)) he
  have hend : (N : ZMod p) ^ n = ((if p ∣ N then 0 else 1 : ℕ) : ZMod p) := by
    by_cases h : p ∣ N
    · simp [h, (ZMod.natCast_eq_zero_iff N p).mpr h, hn.ne']
    · simpa [h] using fermat_power hp hd h
  have hsum := sum_Ico_consecutive (fun i : ℕ => (i : ZMod p) ^ n)
    (show 1 ≤ k by omega) hkN
  rw [hcast, hend, prime_prefix_count hp hn hd hk,
    prime_prefix_count hp hn hd (hk.trans_le hkN)] at hsum
  rw [← Nat.cast_add] at hsum
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hsum.symm

/-- The suffix's nonmultiple count computed from its length alone
determines which endpoint residues are possible. -/
theorem prime_suffix_count_endpoint_mod {p n N k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ((N - k) - (N - k) / p) % p =
      if N % p = 0 then 0 else if N % p ≤ (N - k) % p then 2 else 1 := by
  let a := k - 1
  let L := N - k
  let carry := (a + L) / p - (a / p + L / p)
  let endpoint := if p ∣ N then 0 else 1
  have ha : N - 1 = a + L := by dsimp [a, L]; omega
  have hlo : a / p + L / p ≤ (a + L) / p := Nat.div_add_div_le_add_div
  have hhi := Nat.add_div_le_div_add_div_add_one a L p
  have hcarry : carry ≤ 1 := by dsimp [carry]; omega
  have hend : endpoint ≤ 1 := by dsimp [endpoint]; split <;> decide
  have hrel : (a + L - (a + L) / p) + carry = (a - a / p) + (L - L / p) := by
    have := Nat.div_le_self a p
    have := Nat.div_le_self L p
    have := Nat.div_le_self (a + L) p
    dsimp [carry]
    omega
  have h := (prime_prefix_congruence hp hn hd hk hkN he).add_right carry
  change ((N - 1) - (N - 1) / p) + carry ≡ (a - a / p) + endpoint + carry [MOD p] at h
  rw [ha, hrel, Nat.add_assoc] at h
  have hmod := Nat.ModEq.add_left_cancel' (a - a / p) h
  change (L - L / p) % p = (endpoint + carry) % p at hmod
  let t := (a + L) % p
  have ht := Nat.mod_lt (a + L) hp.pos
  have hnext : N % p = (t + 1) % p := by
    calc
      _ = (a + L + 1) % p := congrArg (· % p) (by omega)
      _ = _ := by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hcarry_iff : carry = (if t < L % p then 1 else 0) := by
    by_cases hc : p ≤ a % p + L % p
    · have hdiv := Nat.add_div_eq_of_le_mod_add_mod hc hp.pos
      have hsum := Nat.add_mod_add_of_le_add_mod hc
      have hta := Nat.mod_lt a hp.pos
      have hh : t < L % p := by dsimp [t]; omega
      simp [carry, hdiv, hh]
    · have hc' : a % p + L % p < p := by omega
      have hdiv := Nat.add_div_eq_of_add_mod_lt hc'
      have hsum := Nat.add_mod_of_add_mod_lt hc'
      have hh : ¬ t < L % p := by dsimp [t]; omega
      simp [carry, hdiv, hh]
  have hlt : endpoint + carry < p := by omega
  change (L - L / p) % p = _
  rw [hmod, Nat.mod_eq_of_lt hlt]
  by_cases hN : N % p = 0
  · have hn1 : t + 1 = p := by
      by_contra hne
      have ht' : t + 1 < p := by dsimp [t]; omega
      rw [Nat.mod_eq_of_lt ht', hN] at hnext
      omega
    have hr := Nat.mod_lt L hp.pos
    have hnocarry : ¬ t < L % p := by omega
    have hdiv : p ∣ N := Nat.dvd_of_mod_eq_zero hN
    simp [endpoint, hN, hdiv, hcarry_iff, hnocarry]
  · have hn1 : t + 1 < p := by
      by_contra! hge
      have heq : t + 1 = p := by dsimp [t] at *; omega
      rw [heq, Nat.mod_self] at hnext
      exact hN hnext
    rw [Nat.mod_eq_of_lt hn1] at hnext
    have hdiv : ¬ p ∣ N := fun h => hN (Nat.mod_eq_zero_of_dvd h)
    have hle : t < L % p ↔ N % p ≤ L % p := by omega
    simp only [endpoint, hdiv, if_false, hN, hcarry_iff, hle]
    change 1 + (if N % p ≤ L % p then 1 else 0) = _
    split <;> decide

/-- The nonmultiple count computed from the length has residue at most two. -/
theorem prime_suffix_count_mod_le_two {p n N k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p - 1 ∣ n) (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ((N - k) - (N - k) / p) % p ≤ 2 := by
  by_cases h : 3 ≤ p
  · rw [prime_suffix_count_endpoint_mod hp h hn hd hk hkN he]
    split <;> (try split) <;> decide
  · exact (Nat.mod_lt _ hp.pos).le.trans (by omega)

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

/-- The nonmultiple count computed from a length is periodic modulo
the divisor, with period the square of the divisor. -/
theorem prefix_count_mod_square {p : ℕ} (hp : 0 < p) (a : ℕ) :
    (a - a / p) % p = (a % (p * p) - a % (p * p) / p) % p := by
  let r := a % (p * p)
  let q := p * (a / (p * p))
  have ha : a = r + q * p := by
    dsimp [r, q]
    rw [mul_comm p (a / (p * p)), mul_assoc, mul_comm (a / (p * p))]
    exact (Nat.mod_add_div a (p * p)).symm
  have hd : a / p = r / p + q := by
    rw [ha, mul_comm q p, Nat.add_mul_div_left _ _ hp]
  have hr := Nat.div_le_self r p
  have hq : q ≤ q * p := by
    simpa using Nat.mul_le_mul_left q (show 1 ≤ p by omega)
  have hc : a - a / p = (r - r / p) + (q * p - q) := by omega
  have hz : (q * p - q) % p = 0 := by
    rw [show q * p - q = q * (p - 1) by simp [Nat.mul_sub]]
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨(a / (p * p)) * (p - 1), by dsimp [q]; ring⟩
  rw [hc, Nat.add_mod, hz, add_zero, Nat.mod_mod]

/-- Every positive even-exponent witness excludes the length residues
three and five modulo nine. -/
theorem suffix_length_not_three_or_five {n N k : ℕ} (hn : 0 < n) (heven : Even n)
    (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (N - k) % 9 ≠ 3 ∧ (N - k) % 9 ≠ 5 := by
  have hd : 3 - 1 ∣ n := heven.two_dvd
  have h := prime_prefix_congruence (by decide : Nat.Prime 3) hn hd hk hkN he
  let a : Fin 9 := ⟨(N - 1) % 9, Nat.mod_lt _ (by decide)⟩
  let b : Fin 9 := ⟨(k - 1) % 9, Nat.mod_lt _ (by decide)⟩
  have hN : 3 ∣ N ↔ (a.val + 1) % 3 = 0 := by
    change 3 ∣ N ↔ ((N - 1) % 9 + 1) % 3 = 0
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hlen : (N - k) % 9 = (a.val + 9 - b.val) % 9 := by
    change (N - k) % 9 = ((N - 1) % 9 + 9 - (k - 1) % 9) % 9
    omega
  have htable : ∀ a b : Fin 9,
      ((a.val - a.val / 3) % 3 =
        ((b.val - b.val / 3) + (if (a.val + 1) % 3 = 0 then 0 else 1)) % 3) →
        (a.val + 9 - b.val) % 9 ≠ 3 ∧ (a.val + 9 - b.val) % 9 ≠ 5 := by decide
  rw [hlen]
  apply htable
  change _ % 3 = _ % 3 at h
  have hite : (if 3 ∣ N then 0 else 1 : ℕ) = if (a.val + 1) % 3 = 0 then 0 else 1 := by
    by_cases hdiv : 3 ∣ N
    · simp [hdiv, hN.mp hdiv]
    · have hnot : (a.val + 1) % 3 ≠ 0 := fun hz => hdiv (hN.mpr hz)
      simp [hdiv, hnot]
  rw [prefix_count_mod_square (by decide : 0 < 3) (N - 1), hite, Nat.add_mod, prefix_count_mod_square (by decide : 0 < 3) (k - 1),
    ← Nat.add_mod] at h
  exact h

/-- Length residues excluded modulo 25 when four divides the exponent. -/
theorem suffix_length_exclusions_mod_twenty_five {n N k : ℕ}
    (hn : 0 < n) (hd : 4 ∣ n) (hk : 0 < k) (hkN : k ≤ N)
    (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (N - k) % 25 ∉ ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ) := by
  have h := prime_prefix_congruence (by decide : Nat.Prime 5) hn hd hk hkN he
  let a : Fin 25 := ⟨(N - 1) % 25, Nat.mod_lt _ (by decide)⟩
  let b : Fin 25 := ⟨(k - 1) % 25, Nat.mod_lt _ (by decide)⟩
  have hN : 5 ∣ N ↔ (a.val + 1) % 5 = 0 := by
    change 5 ∣ N ↔ ((N - 1) % 25 + 1) % 5 = 0
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hlen : (N - k) % 25 = (a.val + 25 - b.val) % 25 := by
    change (N - k) % 25 = ((N - 1) % 25 + 25 - (k - 1) % 25) % 25
    omega
  have htable : ∀ a b : Fin 25,
      ((a.val - a.val / 5) % 5 =
        ((b.val - b.val / 5) + (if (a.val + 1) % 5 = 0 then 0 else 1)) % 5) →
        (a.val + 25 - b.val) % 25 ∉
          ({3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 22, 23} : Finset ℕ) := by decide
  rw [hlen]
  apply htable
  change _ % 5 = _ % 5 at h
  have hite : (if 5 ∣ N then 0 else 1 : ℕ) = if (a.val + 1) % 5 = 0 then 0 else 1 := by
    by_cases hdiv : 5 ∣ N
    · simp [hdiv, hN.mp hdiv]
    · have hnot : (a.val + 1) % 5 ≠ 0 := fun hz => hdiv (hN.mpr hz)
      simp [hdiv, hnot]
  rw [prefix_count_mod_square (by decide : 0 < 5) (N - 1), hite, Nat.add_mod, prefix_count_mod_square (by decide : 0 < 5) (k - 1),
    ← Nat.add_mod] at h
  exact h

/-- A prime right endpoint cannot be one more than a divisor of the
exponent. -/
theorem prime_endpoint_pred_not_dvd {n N k : ℕ} (hN : N.Prime) (hn : 0 < n)
    (hkN : k + 2 ≤ N) (he : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    ¬ N - 1 ∣ n := by
  intro hd
  have := prime_lt_suffix_length hN hn hd (dvd_refl N) hkN he
  omega

end A230718
