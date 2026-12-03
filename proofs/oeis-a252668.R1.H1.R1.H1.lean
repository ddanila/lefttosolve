import OMAReductions.R_oeis_a252668_R1_H1_R1

private theorem digitSum_split (n width : ℕ) :
    (Nat.digits 10 n).sum = (Nat.digits 10 (n % 10 ^ width)).sum +
      (Nat.digits 10 (n / 10 ^ width)).sum := by
  have hpos : 0 < (10 : ℕ) ^ width := pow_pos (by decide) _
  have hmod := Nat.mod_add_div n (10 ^ width)
  by_cases h : n / 10 ^ width = 0
  · rw [h, mul_zero, add_zero] at hmod
    simp [h, hmod]
  · have hlen : (Nat.digits 10 (n % 10 ^ width)).length ≤ width :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ hpos)
    have he := Nat.digits_append_zeroes_append_digits
      (k := width - (Nat.digits 10 (n % 10 ^ width)).length) (n := n % 10 ^ width)
      (by decide : 1 < 10) (Nat.pos_of_ne_zero h)
    rw [Nat.add_sub_of_le hlen, hmod] at he
    simpa only [List.sum_append_nat, List.sum_replicate, nsmul_zero, add_zero] using
      (congrArg List.sum he).symm

private def withNatValue (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n + 1 with
  | 0 => f n
  | m + 1 => f m

private theorem withNatValue_eq (n : ℕ) (f : ℕ → ℕ) : withNatValue n f = f n := rfl

private def digitSumFast : ℕ → ℕ → ℕ
  | 0, n => (Nat.digits 10 n).sum
  | fuel + 1, n =>
    if n = 0 then 0 else
      let radix := 10 ^ (16 * 2 ^ fuel)
      withNatValue (n % radix) (digitSumFast fuel) + withNatValue (n / radix) (digitSumFast fuel)

private theorem digitSumFast_eq (fuel n : ℕ) : digitSumFast fuel n = (Nat.digits 10 n).sum := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rw [digitSumFast]
    split
    · simp_all
    · dsimp only
      rw [withNatValue_eq, withNatValue_eq, ih, ih]
      exact (digitSum_split n (16 * 2 ^ fuel)).symm

private theorem dvd_odd_part {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ m) :
    p ∣ m / 2 ^ padicValNat 2 m := by
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h =>
    (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have hpow := hc.pow_right (padicValNat 2 m)
  have he : (m / 2 ^ padicValNat 2 m) * 2 ^ padicValNat 2 m = m :=
    Nat.div_mul_cancel pow_padicValNat_dvd
  apply hpow.dvd_mul_right.mp
  rwa [he]

private def smallFactorial : ℕ := 39455239697206586511897471180120610571436503407643446275224357528369751562996629334879591940103770870906880000000000000000000

private theorem smallFactorial_eq : smallFactorial = Nat.factorial 83 := by decide

private def testedPrime (p : ℕ) : Bool :=
  if p ≤ 83 then decide p.Prime else p.gcd smallFactorial == 1

private theorem testedPrime_eq (p : ℕ) (bound : p < 84 ^ 2) : testedPrime p = decide p.Prime := by
  unfold testedPrime
  split
  · rfl
  next above =>
    rw [smallFactorial_eq]
    by_cases hp : p.Prime
    · have hc : p.gcd (Nat.factorial 83) = 1 := hp.coprime_factorial_of_lt (by omega)
      simp [hc, hp]
    · have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hp
      have hle : p.minFac ≤ 83 := by
        by_contra! h
        have hm : 84 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hprime := Nat.minFac_prime (by omega : p ≠ 1)
      have hn : p.gcd (Nat.factorial 83) ≠ 1 := by
        intro e
        have h := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hprime.pos hle)
        rw [e] at h
        exact hprime.ne_one (Nat.dvd_one.mp h)
      simp [hn, hp]

private def primeStep (p q : ℕ) : Bool :=
  (decide (p < q ∧ q < 84 ^ 2) && testedPrime q) &&
    (List.range (q - p - 1)).all (fun j => !testedPrime (p + 1 + j))

private theorem primeStep_sound {i p q : ℕ} (prev : Nat.nth Nat.Prime i = p)
    (checked : primeStep p q = true) : Nat.nth Nat.Prime (i + 1) = q := by
  obtain ⟨step, gap⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨bounds, hq⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨hpq, hbound⟩ := of_decide_eq_true bounds
  rw [testedPrime_eq q hbound] at hq
  have hlt : p < Nat.nth Nat.Prime (i + 1) := by
    rw [← prev]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
  apply le_antisymm
  · by_contra! h
    have bad := Nat.le_nth_of_lt_nth_succ h (of_decide_eq_true hq : q.Prime)
    omega
  · by_contra! h
    let j := Nat.nth Nat.Prime (i + 1) - p - 1
    have hj : j ∈ List.range (q - p - 1) := List.mem_range.mpr (by dsimp [j]; omega)
    have he : p + 1 + j = Nat.nth Nat.Prime (i + 1) := by dsimp [j]; omega
    have hh := List.all_eq_true.mp gap _ hj
    rw [he, testedPrime_eq _ (h.trans hbound)] at hh
    simp [Nat.prime_nth_prime] at hh

open OMA.S_oeis_a252668

private def claim (n : ℕ) : Prop := ∃ k : ℕ, pr n ∣ s k

private theorem witness {n p : ℕ} (k fuel : ℕ) (rank : Nat.nth Nat.Prime (n - 1) = p)
    (hp2 : 2 < p) (check : withNatValue (5 ^ k) (digitSumFast fuel) % p = 0) : claim n := by
  have hp : p.Prime := rank ▸ Nat.prime_nth_prime (n - 1)
  have hd := Nat.dvd_of_mod_eq_zero check
  rw [withNatValue_eq, digitSumFast_eq] at hd
  exact ⟨k, show Nat.nth Nat.Prime (n - 1) ∣ s k from rank.symm ▸ dvd_odd_part hp hp2 hd⟩

private theorem rank2 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
private theorem rank3 : Nat.nth Nat.Prime 2 = 5 :=
  primeStep_sound rank2 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness3 : claim 3 := witness 1 0 rank3 (by decide) (by decide +kernel)
private theorem rank4 : Nat.nth Nat.Prime 3 = 7 :=
  primeStep_sound rank3 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness4 : claim 4 := witness 2 0 rank4 (by decide) (by decide +kernel)
private theorem rank5 : Nat.nth Nat.Prime 4 = 11 :=
  primeStep_sound rank4 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness5 : claim 5 := witness 5 0 rank5 (by decide) (by decide +kernel)
private theorem rank6 : Nat.nth Nat.Prime 5 = 13 :=
  primeStep_sound rank5 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness6 : claim 6 := witness 4 0 rank6 (by decide) (by decide +kernel)
private theorem rank7 : Nat.nth Nat.Prime 6 = 17 :=
  primeStep_sound rank6 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness7 : claim 7 := witness 14 0 rank7 (by decide) (by decide +kernel)
private theorem rank8 : Nat.nth Nat.Prime 7 = 19 :=
  primeStep_sound rank7 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness8 : claim 8 := witness 6 0 rank8 (by decide) (by decide +kernel)
private theorem rank9 : Nat.nth Nat.Prime 8 = 23 :=
  primeStep_sound rank8 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness9 : claim 9 := witness 7 0 rank9 (by decide) (by decide +kernel)
private theorem rank10 : Nat.nth Nat.Prime 9 = 29 :=
  primeStep_sound rank9 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness10 : claim 10 := witness 16 0 rank10 (by decide) (by decide +kernel)
private theorem rank11 : Nat.nth Nat.Prime 10 = 31 :=
  primeStep_sound rank10 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness11 : claim 11 := witness 21 0 rank11 (by decide) (by decide +kernel)
private theorem rank12 : Nat.nth Nat.Prime 11 = 37 :=
  primeStep_sound rank11 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness12 : claim 12 := witness 23 1 rank12 (by decide) (by decide +kernel)
private theorem rank13 : Nat.nth Nat.Prime 12 = 41 :=
  primeStep_sound rank12 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness13 : claim 13 := witness 24 1 rank13 (by decide) (by decide +kernel)
private theorem rank14 : Nat.nth Nat.Prime 13 = 43 :=
  primeStep_sound rank13 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness14 : claim 14 := witness 57 2 rank14 (by decide) (by decide +kernel)
private theorem rank15 : Nat.nth Nat.Prime 14 = 47 :=
  primeStep_sound rank14 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness15 : claim 15 := witness 109 3 rank15 (by decide) (by decide +kernel)
private theorem rank16 : Nat.nth Nat.Prime 15 = 53 :=
  primeStep_sound rank15 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness16 : claim 16 := witness 32 1 rank16 (by decide) (by decide +kernel)
private theorem rank17 : Nat.nth Nat.Prime 16 = 59 :=
  primeStep_sound rank16 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness17 : claim 17 := witness 19 0 rank17 (by decide) (by decide +kernel)
private theorem rank18 : Nat.nth Nat.Prime 17 = 61 :=
  primeStep_sound rank17 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness18 : claim 18 := witness 20 0 rank18 (by decide) (by decide +kernel)
private theorem rank19 : Nat.nth Nat.Prime 18 = 67 :=
  primeStep_sound rank18 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness19 : claim 19 := witness 22 0 rank19 (by decide) (by decide +kernel)
private theorem rank20 : Nat.nth Nat.Prime 19 = 71 :=
  primeStep_sound rank19 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness20 : claim 20 := witness 186 4 rank20 (by decide) (by decide +kernel)
private theorem rank21 : Nat.nth Nat.Prime 20 = 73 :=
  primeStep_sound rank20 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness21 : claim 21 := witness 177 3 rank21 (by decide) (by decide +kernel)
private theorem rank22 : Nat.nth Nat.Prime 21 = 79 :=
  primeStep_sound rank21 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness22 : claim 22 := witness 26 1 rank22 (by decide) (by decide +kernel)
private theorem rank23 : Nat.nth Nat.Prime 22 = 83 :=
  primeStep_sound rank22 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness23 : claim 23 := witness 29 1 rank23 (by decide) (by decide +kernel)
private theorem rank24 : Nat.nth Nat.Prime 23 = 89 :=
  primeStep_sound rank23 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness24 : claim 24 := witness 27 1 rank24 (by decide) (by decide +kernel)
private theorem rank25 : Nat.nth Nat.Prime 24 = 97 :=
  primeStep_sound rank24 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness25 : claim 25 := witness 61 2 rank25 (by decide) (by decide +kernel)
private theorem rank26 : Nat.nth Nat.Prime 25 = 101 :=
  primeStep_sound rank25 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness26 : claim 26 := witness 236 4 rank26 (by decide) (by decide +kernel)
private theorem rank27 : Nat.nth Nat.Prime 26 = 103 :=
  primeStep_sound rank26 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness27 : claim 27 := witness 34 1 rank27 (by decide) (by decide +kernel)
private theorem rank28 : Nat.nth Nat.Prime 27 = 107 :=
  primeStep_sound rank27 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness28 : claim 28 := witness 160 3 rank28 (by decide) (by decide +kernel)
private theorem rank29 : Nat.nth Nat.Prime 28 = 109 :=
  primeStep_sound rank28 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness29 : claim 29 := witness 36 1 rank29 (by decide) (by decide +kernel)
private theorem rank30 : Nat.nth Nat.Prime 29 = 113 :=
  primeStep_sound rank29 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness30 : claim 30 := witness 78 2 rank30 (by decide) (by decide +kernel)
private theorem rank31 : Nat.nth Nat.Prime 30 = 127 :=
  primeStep_sound rank30 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness31 : claim 31 := witness 54 2 rank31 (by decide) (by decide +kernel)
private theorem rank32 : Nat.nth Nat.Prime 31 = 131 :=
  primeStep_sound rank31 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness32 : claim 32 := witness 194 4 rank32 (by decide) (by decide +kernel)
private theorem rank33 : Nat.nth Nat.Prime 32 = 137 :=
  primeStep_sound rank32 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness33 : claim 33 := witness 41 1 rank33 (by decide) (by decide +kernel)
private theorem rank34 : Nat.nth Nat.Prime 33 = 139 :=
  primeStep_sound rank33 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness34 : claim 34 := witness 87 2 rank34 (by decide) (by decide +kernel)
private theorem rank35 : Nat.nth Nat.Prime 34 = 149 :=
  primeStep_sound rank34 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness35 : claim 35 := witness 43 1 rank35 (by decide) (by decide +kernel)
private theorem rank36 : Nat.nth Nat.Prime 35 = 151 :=
  primeStep_sound rank35 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness36 : claim 36 := witness 44 1 rank36 (by decide) (by decide +kernel)
private theorem rank37 : Nat.nth Nat.Prime 36 = 157 :=
  primeStep_sound rank36 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness37 : claim 37 := witness 188 4 rank37 (by decide) (by decide +kernel)
private theorem rank38 : Nat.nth Nat.Prime 37 = 163 :=
  primeStep_sound rank37 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness38 : claim 38 := witness 253 4 rank38 (by decide) (by decide +kernel)
private theorem rank39 : Nat.nth Nat.Prime 38 = 167 :=
  primeStep_sound rank38 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness39 : claim 39 := witness 55 2 rank39 (by decide) (by decide +kernel)
private theorem rank40 : Nat.nth Nat.Prime 39 = 173 :=
  primeStep_sound rank39 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness40 : claim 40 := witness 118 3 rank40 (by decide) (by decide +kernel)
private theorem rank41 : Nat.nth Nat.Prime 40 = 179 :=
  primeStep_sound rank40 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness41 : claim 41 := witness 229 4 rank41 (by decide) (by decide +kernel)
private theorem rank42 : Nat.nth Nat.Prime 41 = 181 :=
  primeStep_sound rank41 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness42 : claim 42 := witness 66 2 rank42 (by decide) (by decide +kernel)
private theorem rank43 : Nat.nth Nat.Prime 42 = 191 :=
  primeStep_sound rank42 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness43 : claim 43 := witness 59 2 rank43 (by decide) (by decide +kernel)
private theorem rank44 : Nat.nth Nat.Prime 43 = 193 :=
  primeStep_sound rank43 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness44 : claim 44 := witness 70 2 rank44 (by decide) (by decide +kernel)
private theorem rank45 : Nat.nth Nat.Prime 44 = 197 :=
  primeStep_sound rank44 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness45 : claim 45 := witness 69 2 rank45 (by decide) (by decide +kernel)
private theorem rank46 : Nat.nth Nat.Prime 45 = 199 :=
  primeStep_sound rank45 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness46 : claim 46 := witness 60 2 rank46 (by decide) (by decide +kernel)
private theorem rank47 : Nat.nth Nat.Prime 46 = 211 :=
  primeStep_sound rank46 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness47 : claim 47 := witness 58 2 rank47 (by decide) (by decide +kernel)
private theorem rank48 : Nat.nth Nat.Prime 47 = 223 :=
  primeStep_sound rank47 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness48 : claim 48 := witness 508 5 rank48 (by decide) (by decide +kernel)
private theorem rank49 : Nat.nth Nat.Prime 48 = 227 :=
  primeStep_sound rank48 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness49 : claim 49 := witness 279 4 rank49 (by decide) (by decide +kernel)
private theorem rank50 : Nat.nth Nat.Prime 49 = 229 :=
  primeStep_sound rank49 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness50 : claim 50 := witness 147 3 rank50 (by decide) (by decide +kernel)
private theorem rank51 : Nat.nth Nat.Prime 50 = 233 :=
  primeStep_sound rank50 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness51 : claim 51 := witness 81 2 rank51 (by decide) (by decide +kernel)
private theorem rank52 : Nat.nth Nat.Prime 51 = 239 :=
  primeStep_sound rank51 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness52 : claim 52 := witness 610 5 rank52 (by decide) (by decide +kernel)
private theorem rank53 : Nat.nth Nat.Prime 52 = 241 :=
  primeStep_sound rank52 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness53 : claim 53 := witness 74 2 rank53 (by decide) (by decide +kernel)
private theorem rank54 : Nat.nth Nat.Prime 53 = 251 :=
  primeStep_sound rank53 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness54 : claim 54 := witness 325 4 rank54 (by decide) (by decide +kernel)
private theorem rank55 : Nat.nth Nat.Prime 54 = 257 :=
  primeStep_sound rank54 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness55 : claim 55 := witness 85 2 rank55 (by decide) (by decide +kernel)
private theorem rank56 : Nat.nth Nat.Prime 55 = 263 :=
  primeStep_sound rank55 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness56 : claim 56 := witness 101 3 rank56 (by decide) (by decide +kernel)
private theorem rank57 : Nat.nth Nat.Prime 56 = 269 :=
  primeStep_sound rank56 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness57 : claim 57 := witness 75 2 rank57 (by decide) (by decide +kernel)
private theorem rank58 : Nat.nth Nat.Prime 57 = 271 :=
  primeStep_sound rank57 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness58 : claim 58 := witness 179 3 rank58 (by decide) (by decide +kernel)
private theorem rank59 : Nat.nth Nat.Prime 58 = 277 :=
  primeStep_sound rank58 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness59 : claim 59 := witness 459 5 rank59 (by decide) (by decide +kernel)
private theorem rank60 : Nat.nth Nat.Prime 59 = 281 :=
  primeStep_sound rank59 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness60 : claim 60 := witness 369 5 rank60 (by decide) (by decide +kernel)
private theorem rank61 : Nat.nth Nat.Prime 60 = 283 :=
  primeStep_sound rank60 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness61 : claim 61 := witness 100 3 rank61 (by decide) (by decide +kernel)
private theorem rank62 : Nat.nth Nat.Prime 61 = 293 :=
  primeStep_sound rank61 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness62 : claim 62 := witness 97 3 rank62 (by decide) (by decide +kernel)
private theorem rank63 : Nat.nth Nat.Prime 62 = 307 :=
  primeStep_sound rank62 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness63 : claim 63 := witness 463 5 rank63 (by decide) (by decide +kernel)
private theorem rank64 : Nat.nth Nat.Prime 63 = 311 :=
  primeStep_sound rank63 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness64 : claim 64 := witness 91 2 rank64 (by decide) (by decide +kernel)
private theorem rank65 : Nat.nth Nat.Prime 64 = 313 :=
  primeStep_sound rank64 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness65 : claim 65 := witness 193 4 rank65 (by decide) (by decide +kernel)
private theorem rank66 : Nat.nth Nat.Prime 65 = 317 :=
  primeStep_sound rank65 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness66 : claim 66 := witness 95 3 rank66 (by decide) (by decide +kernel)
private theorem rank67 : Nat.nth Nat.Prime 66 = 331 :=
  primeStep_sound rank66 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness67 : claim 67 := witness 205 4 rank67 (by decide) (by decide +kernel)
private theorem rank68 : Nat.nth Nat.Prime 67 = 337 :=
  primeStep_sound rank67 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness68 : claim 68 := witness 422 5 rank68 (by decide) (by decide +kernel)
private theorem rank69 : Nat.nth Nat.Prime 68 = 347 :=
  primeStep_sound rank68 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness69 : claim 69 := witness 548 5 rank69 (by decide) (by decide +kernel)
private theorem rank70 : Nat.nth Nat.Prime 69 = 349 :=
  primeStep_sound rank69 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness70 : claim 70 := witness 110 3 rank70 (by decide) (by decide +kernel)
private theorem rank71 : Nat.nth Nat.Prime 70 = 353 :=
  primeStep_sound rank70 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness71 : claim 71 := witness 125 3 rank71 (by decide) (by decide +kernel)
private theorem rank72 : Nat.nth Nat.Prime 71 = 359 :=
  primeStep_sound rank71 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness72 : claim 72 := witness 218 4 rank72 (by decide) (by decide +kernel)
private theorem rank73 : Nat.nth Nat.Prime 72 = 367 :=
  primeStep_sound rank72 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness73 : claim 73 := witness 265 4 rank73 (by decide) (by decide +kernel)
private theorem rank74 : Nat.nth Nat.Prime 73 = 373 :=
  primeStep_sound rank73 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness74 : claim 74 := witness 488 5 rank74 (by decide) (by decide +kernel)
private theorem rank75 : Nat.nth Nat.Prime 74 = 379 :=
  primeStep_sound rank74 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness75 : claim 75 := witness 263 4 rank75 (by decide) (by decide +kernel)
private theorem rank76 : Nat.nth Nat.Prime 75 = 383 :=
  primeStep_sound rank75 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness76 : claim 76 := witness 626 5 rank76 (by decide) (by decide +kernel)
private theorem rank77 : Nat.nth Nat.Prime 76 = 389 :=
  primeStep_sound rank76 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness77 : claim 77 := witness 131 3 rank77 (by decide) (by decide +kernel)
private theorem rank78 : Nat.nth Nat.Prime 77 = 397 :=
  primeStep_sound rank77 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness78 : claim 78 := witness 239 4 rank78 (by decide) (by decide +kernel)
private theorem rank79 : Nat.nth Nat.Prime 78 = 401 :=
  primeStep_sound rank78 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness79 : claim 79 := witness 133 3 rank79 (by decide) (by decide +kernel)
private theorem rank80 : Nat.nth Nat.Prime 79 = 409 :=
  primeStep_sound rank79 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness80 : claim 80 := witness 112 3 rank80 (by decide) (by decide +kernel)
private theorem rank81 : Nat.nth Nat.Prime 80 = 419 :=
  primeStep_sound rank80 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness81 : claim 81 := witness 127 3 rank81 (by decide) (by decide +kernel)
private theorem rank82 : Nat.nth Nat.Prime 81 = 421 :=
  primeStep_sound rank81 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness82 : claim 82 := witness 552 5 rank82 (by decide) (by decide +kernel)
private theorem rank83 : Nat.nth Nat.Prime 82 = 431 :=
  primeStep_sound rank82 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness83 : claim 83 := witness 129 3 rank83 (by decide) (by decide +kernel)
private theorem rank84 : Nat.nth Nat.Prime 83 = 433 :=
  primeStep_sound rank83 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness84 : claim 84 := witness 550 5 rank84 (by decide) (by decide +kernel)
private theorem rank85 : Nat.nth Nat.Prime 84 = 439 :=
  primeStep_sound rank84 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness85 : claim 85 := witness 134 3 rank85 (by decide) (by decide +kernel)
private theorem rank86 : Nat.nth Nat.Prime 85 = 443 :=
  primeStep_sound rank85 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness86 : claim 86 := witness 531 5 rank86 (by decide) (by decide +kernel)
private theorem rank87 : Nat.nth Nat.Prime 86 = 449 :=
  primeStep_sound rank86 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness87 : claim 87 := witness 284 4 rank87 (by decide) (by decide +kernel)
private theorem rank88 : Nat.nth Nat.Prime 87 = 457 :=
  primeStep_sound rank87 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness88 : claim 88 := witness 146 3 rank88 (by decide) (by decide +kernel)
private theorem rank89 : Nat.nth Nat.Prime 88 = 461 :=
  primeStep_sound rank88 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness89 : claim 89 := witness 143 3 rank89 (by decide) (by decide +kernel)
private theorem rank90 : Nat.nth Nat.Prime 89 = 463 :=
  primeStep_sound rank89 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness90 : claim 90 := witness 142 3 rank90 (by decide) (by decide +kernel)
private theorem rank91 : Nat.nth Nat.Prime 90 = 467 :=
  primeStep_sound rank90 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness91 : claim 91 := witness 730 5 rank91 (by decide) (by decide +kernel)
private theorem rank92 : Nat.nth Nat.Prime 91 = 479 :=
  primeStep_sound rank91 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness92 : claim 92 := witness 304 4 rank92 (by decide) (by decide +kernel)
private theorem rank93 : Nat.nth Nat.Prime 92 = 487 :=
  primeStep_sound rank92 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness93 : claim 93 := witness 317 4 rank93 (by decide) (by decide +kernel)
private theorem rank94 : Nat.nth Nat.Prime 93 = 491 :=
  primeStep_sound rank93 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness94 : claim 94 := witness 776 6 rank94 (by decide) (by decide +kernel)
private theorem rank95 : Nat.nth Nat.Prime 94 = 499 :=
  primeStep_sound rank94 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness95 : claim 95 := witness 333 4 rank95 (by decide) (by decide +kernel)
private theorem rank96 : Nat.nth Nat.Prime 95 = 503 :=
  primeStep_sound rank95 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness96 : claim 96 := witness 153 3 rank96 (by decide) (by decide +kernel)
private theorem rank97 : Nat.nth Nat.Prime 96 = 509 :=
  primeStep_sound rank96 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness97 : claim 97 := witness 157 3 rank97 (by decide) (by decide +kernel)
private theorem rank98 : Nat.nth Nat.Prime 97 = 521 :=
  primeStep_sound rank97 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness98 : claim 98 := witness 165 3 rank98 (by decide) (by decide +kernel)
private theorem rank99 : Nat.nth Nat.Prime 98 = 523 :=
  primeStep_sound rank98 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness99 : claim 99 := witness 706 5 rank99 (by decide) (by decide +kernel)
private theorem rank100 : Nat.nth Nat.Prime 99 = 541 :=
  primeStep_sound rank99 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness100 : claim 100 := witness 156 3 rank100 (by decide) (by decide +kernel)
private theorem rank101 : Nat.nth Nat.Prime 100 = 547 :=
  primeStep_sound rank100 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness101 : claim 101 := witness 690 5 rank101 (by decide) (by decide +kernel)
private theorem rank102 : Nat.nth Nat.Prime 101 = 557 :=
  primeStep_sound rank101 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness102 : claim 102 := witness 886 6 rank102 (by decide) (by decide +kernel)
private theorem rank103 : Nat.nth Nat.Prime 102 = 563 :=
  primeStep_sound rank102 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness103 : claim 103 := witness 1789 7 rank103 (by decide) (by decide +kernel)
private theorem rank104 : Nat.nth Nat.Prime 103 = 569 :=
  primeStep_sound rank103 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness104 : claim 104 := witness 358 4 rank104 (by decide) (by decide +kernel)
private theorem rank105 : Nat.nth Nat.Prime 104 = 571 :=
  primeStep_sound rank104 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness105 : claim 105 := witness 178 3 rank105 (by decide) (by decide +kernel)
private theorem rank106 : Nat.nth Nat.Prime 105 = 577 :=
  primeStep_sound rank105 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness106 : claim 106 := witness 712 5 rank106 (by decide) (by decide +kernel)
private theorem rank107 : Nat.nth Nat.Prime 106 = 587 :=
  primeStep_sound rank106 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness107 : claim 107 := witness 918 6 rank107 (by decide) (by decide +kernel)
private theorem rank108 : Nat.nth Nat.Prime 107 = 593 :=
  primeStep_sound rank107 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness108 : claim 108 := witness 189 4 rank108 (by decide) (by decide +kernel)
private theorem rank109 : Nat.nth Nat.Prime 108 = 599 :=
  primeStep_sound rank108 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness109 : claim 109 := witness 187 4 rank109 (by decide) (by decide +kernel)
private theorem rank110 : Nat.nth Nat.Prime 109 = 601 :=
  primeStep_sound rank109 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness110 : claim 110 := witness 391 5 rank110 (by decide) (by decide +kernel)
private theorem rank111 : Nat.nth Nat.Prime 110 = 607 :=
  primeStep_sound rank110 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness111 : claim 111 := witness 381 5 rank111 (by decide) (by decide +kernel)
private theorem rank112 : Nat.nth Nat.Prime 111 = 613 :=
  primeStep_sound rank111 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness112 : claim 112 := witness 389 5 rank112 (by decide) (by decide +kernel)
private theorem rank113 : Nat.nth Nat.Prime 112 = 617 :=
  primeStep_sound rank112 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness113 : claim 113 := witness 384 5 rank113 (by decide) (by decide +kernel)
private theorem rank114 : Nat.nth Nat.Prime 113 = 619 :=
  primeStep_sound rank113 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness114 : claim 114 := witness 1583 7 rank114 (by decide) (by decide +kernel)
private theorem rank115 : Nat.nth Nat.Prime 114 = 631 :=
  primeStep_sound rank114 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness115 : claim 115 := witness 1003 6 rank115 (by decide) (by decide +kernel)
private theorem rank116 : Nat.nth Nat.Prime 115 = 641 :=
  primeStep_sound rank115 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness116 : claim 116 := witness 197 4 rank116 (by decide) (by decide +kernel)
private theorem rank117 : Nat.nth Nat.Prime 116 = 643 :=
  primeStep_sound rank116 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness117 : claim 117 := witness 196 4 rank117 (by decide) (by decide +kernel)
private theorem rank118 : Nat.nth Nat.Prime 117 = 647 :=
  primeStep_sound rank117 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness118 : claim 118 := witness 416 5 rank118 (by decide) (by decide +kernel)
private theorem rank119 : Nat.nth Nat.Prime 118 = 653 :=
  primeStep_sound rank118 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness119 : claim 119 := witness 414 5 rank119 (by decide) (by decide +kernel)
private theorem rank120 : Nat.nth Nat.Prime 119 = 659 :=
  primeStep_sound rank119 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness120 : claim 120 := witness 221 4 rank120 (by decide) (by decide +kernel)
private theorem rank121 : Nat.nth Nat.Prime 120 = 661 :=
  primeStep_sound rank120 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness121 : claim 121 := witness 2014 7 rank121 (by decide) (by decide +kernel)
private theorem rank122 : Nat.nth Nat.Prime 121 = 673 :=
  primeStep_sound rank121 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness122 : claim 122 := witness 212 4 rank122 (by decide) (by decide +kernel)
private theorem rank123 : Nat.nth Nat.Prime 122 = 677 :=
  primeStep_sound rank122 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness123 : claim 123 := witness 861 6 rank123 (by decide) (by decide +kernel)
private theorem rank124 : Nat.nth Nat.Prime 123 = 683 :=
  primeStep_sound rank123 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness124 : claim 124 := witness 219 4 rank124 (by decide) (by decide +kernel)
private theorem rank125 : Nat.nth Nat.Prime 124 = 691 :=
  primeStep_sound rank124 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness125 : claim 125 := witness 427 5 rank125 (by decide) (by decide +kernel)
private theorem rank126 : Nat.nth Nat.Prime 125 = 701 :=
  primeStep_sound rank125 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness126 : claim 126 := witness 3738 8 rank126 (by decide) (by decide +kernel)
private theorem rank127 : Nat.nth Nat.Prime 126 = 709 :=
  primeStep_sound rank126 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness127 : claim 127 := witness 876 6 rank127 (by decide) (by decide +kernel)
private theorem rank128 : Nat.nth Nat.Prime 127 = 719 :=
  primeStep_sound rank127 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness128 : claim 128 := witness 1589 7 rank128 (by decide) (by decide +kernel)
private theorem rank129 : Nat.nth Nat.Prime 128 = 727 :=
  primeStep_sound rank128 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness129 : claim 129 := witness 1125 6 rank129 (by decide) (by decide +kernel)
private theorem rank130 : Nat.nth Nat.Prime 129 = 733 :=
  primeStep_sound rank129 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness130 : claim 130 := witness 226 4 rank130 (by decide) (by decide +kernel)
private theorem rank131 : Nat.nth Nat.Prime 130 = 739 :=
  primeStep_sound rank130 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness131 : claim 131 := witness 4458 8 rank131 (by decide) (by decide +kernel)
private theorem rank132 : Nat.nth Nat.Prime 131 = 743 :=
  primeStep_sound rank131 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness132 : claim 132 := witness 217 4 rank132 (by decide) (by decide +kernel)
private theorem rank133 : Nat.nth Nat.Prime 132 = 751 :=
  primeStep_sound rank132 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness133 : claim 133 := witness 465 5 rank133 (by decide) (by decide +kernel)
private theorem rank134 : Nat.nth Nat.Prime 133 = 757 :=
  primeStep_sound rank133 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness134 : claim 134 := witness 958 6 rank134 (by decide) (by decide +kernel)
private theorem rank135 : Nat.nth Nat.Prime 134 = 761 :=
  primeStep_sound rank134 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness135 : claim 135 := witness 953 6 rank135 (by decide) (by decide +kernel)
private theorem rank136 : Nat.nth Nat.Prime 135 = 769 :=
  primeStep_sound rank135 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness136 : claim 136 := witness 1752 7 rank136 (by decide) (by decide +kernel)
private theorem rank137 : Nat.nth Nat.Prime 136 = 773 :=
  primeStep_sound rank136 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness137 : claim 137 := witness 255 4 rank137 (by decide) (by decide +kernel)
private theorem rank138 : Nat.nth Nat.Prime 137 = 787 :=
  primeStep_sound rank137 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness138 : claim 138 := witness 238 4 rank138 (by decide) (by decide +kernel)
private theorem rank139 : Nat.nth Nat.Prime 138 = 797 :=
  primeStep_sound rank138 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness139 : claim 139 := witness 235 4 rank139 (by decide) (by decide +kernel)
private theorem rank140 : Nat.nth Nat.Prime 139 = 809 :=
  primeStep_sound rank139 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness140 : claim 140 := witness 542 5 rank140 (by decide) (by decide +kernel)
private theorem rank141 : Nat.nth Nat.Prime 140 = 811 :=
  primeStep_sound rank140 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness141 : claim 141 := witness 479 5 rank141 (by decide) (by decide +kernel)
private theorem rank142 : Nat.nth Nat.Prime 141 = 821 :=
  primeStep_sound rank141 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness142 : claim 142 := witness 2621 7 rank142 (by decide) (by decide +kernel)
private theorem rank143 : Nat.nth Nat.Prime 142 = 823 :=
  primeStep_sound rank142 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness143 : claim 143 := witness 567 5 rank143 (by decide) (by decide +kernel)
private theorem rank144 : Nat.nth Nat.Prime 143 = 827 :=
  primeStep_sound rank143 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness144 : claim 144 := witness 2058 7 rank144 (by decide) (by decide +kernel)
private theorem rank145 : Nat.nth Nat.Prime 144 = 829 :=
  primeStep_sound rank144 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness145 : claim 145 := witness 1120 6 rank145 (by decide) (by decide +kernel)
private theorem rank146 : Nat.nth Nat.Prime 145 = 839 :=
  primeStep_sound rank145 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness146 : claim 146 := witness 275 4 rank146 (by decide) (by decide +kernel)
private theorem rank147 : Nat.nth Nat.Prime 146 = 853 :=
  primeStep_sound rank146 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness147 : claim 147 := witness 260 4 rank147 (by decide) (by decide +kernel)
private theorem rank148 : Nat.nth Nat.Prime 147 = 857 :=
  primeStep_sound rank147 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness148 : claim 148 := witness 1053 6 rank148 (by decide) (by decide +kernel)
private theorem rank149 : Nat.nth Nat.Prime 148 = 859 :=
  primeStep_sound rank148 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness149 : claim 149 := witness 274 4 rank149 (by decide) (by decide +kernel)
private theorem rank150 : Nat.nth Nat.Prime 149 = 863 :=
  primeStep_sound rank149 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness150 : claim 150 := witness 1925 7 rank150 (by decide) (by decide +kernel)
private theorem rank151 : Nat.nth Nat.Prime 150 = 877 :=
  primeStep_sound rank150 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness151 : claim 151 := witness 543 5 rank151 (by decide) (by decide +kernel)
private theorem rank152 : Nat.nth Nat.Prime 151 = 881 :=
  primeStep_sound rank151 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness152 : claim 152 := witness 285 4 rank152 (by decide) (by decide +kernel)
private theorem rank153 : Nat.nth Nat.Prime 152 = 883 :=
  primeStep_sound rank152 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness153 : claim 153 := witness 1138 6 rank153 (by decide) (by decide +kernel)
private theorem rank154 : Nat.nth Nat.Prime 153 = 887 :=
  primeStep_sound rank153 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness154 : claim 154 := witness 564 5 rank154 (by decide) (by decide +kernel)
private theorem rank155 : Nat.nth Nat.Prime 154 = 907 :=
  primeStep_sound rank154 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness155 : claim 155 := witness 3720 8 rank155 (by decide) (by decide +kernel)
private theorem rank156 : Nat.nth Nat.Prime 155 = 911 :=
  primeStep_sound rank155 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness156 : claim 156 := witness 2035 7 rank156 (by decide) (by decide +kernel)
private theorem rank157 : Nat.nth Nat.Prime 156 = 919 :=
  primeStep_sound rank156 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness157 : claim 157 := witness 2078 7 rank157 (by decide) (by decide +kernel)
private theorem rank158 : Nat.nth Nat.Prime 157 = 929 :=
  primeStep_sound rank157 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness158 : claim 158 := witness 2113 7 rank158 (by decide) (by decide +kernel)
private theorem rank159 : Nat.nth Nat.Prime 158 = 937 :=
  primeStep_sound rank158 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness159 : claim 159 := witness 2403 7 rank159 (by decide) (by decide +kernel)
private theorem rank160 : Nat.nth Nat.Prime 159 = 941 :=
  primeStep_sound rank159 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness160 : claim 160 := witness 600 5 rank160 (by decide) (by decide +kernel)
private theorem rank161 : Nat.nth Nat.Prime 160 = 947 :=
  primeStep_sound rank160 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness161 : claim 161 := witness 3011 8 rank161 (by decide) (by decide +kernel)
private theorem rank162 : Nat.nth Nat.Prime 161 = 953 :=
  primeStep_sound rank161 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness162 : claim 162 := witness 1237 6 rank162 (by decide) (by decide +kernel)
private theorem rank163 : Nat.nth Nat.Prime 162 = 967 :=
  primeStep_sound rank162 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness163 : claim 163 := witness 298 4 rank163 (by decide) (by decide +kernel)
private theorem rank164 : Nat.nth Nat.Prime 163 = 971 :=
  primeStep_sound rank163 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness164 : claim 164 := witness 303 4 rank164 (by decide) (by decide +kernel)
private theorem rank165 : Nat.nth Nat.Prime 164 = 977 :=
  primeStep_sound rank164 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness165 : claim 165 := witness 1175 6 rank165 (by decide) (by decide +kernel)
private theorem rank166 : Nat.nth Nat.Prime 165 = 983 :=
  primeStep_sound rank165 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness166 : claim 166 := witness 1245 6 rank166 (by decide) (by decide +kernel)
private theorem rank167 : Nat.nth Nat.Prime 166 = 991 :=
  primeStep_sound rank166 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness167 : claim 167 := witness 2186 7 rank167 (by decide) (by decide +kernel)
private theorem rank168 : Nat.nth Nat.Prime 167 = 997 :=
  primeStep_sound rank167 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness168 : claim 168 := witness 655 5 rank168 (by decide) (by decide +kernel)
private theorem rank169 : Nat.nth Nat.Prime 168 = 1009 :=
  primeStep_sound rank168 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness169 : claim 169 := witness 306 4 rank169 (by decide) (by decide +kernel)
private theorem rank170 : Nat.nth Nat.Prime 169 = 1013 :=
  primeStep_sound rank169 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness170 : claim 170 := witness 301 4 rank170 (by decide) (by decide +kernel)
private theorem rank171 : Nat.nth Nat.Prime 170 = 1019 :=
  primeStep_sound rank170 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness171 : claim 171 := witness 311 4 rank171 (by decide) (by decide +kernel)
private theorem rank172 : Nat.nth Nat.Prime 171 = 1021 :=
  primeStep_sound rank171 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness172 : claim 172 := witness 346 4 rank172 (by decide) (by decide +kernel)
private theorem rank173 : Nat.nth Nat.Prime 172 = 1031 :=
  primeStep_sound rank172 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness173 : claim 173 := witness 1295 6 rank173 (by decide) (by decide +kernel)
private theorem rank174 : Nat.nth Nat.Prime 173 = 1033 :=
  primeStep_sound rank173 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness174 : claim 174 := witness 326 4 rank174 (by decide) (by decide +kernel)
private theorem rank175 : Nat.nth Nat.Prime 174 = 1039 :=
  primeStep_sound rank174 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness175 : claim 175 := witness 292 4 rank175 (by decide) (by decide +kernel)
private theorem rank176 : Nat.nth Nat.Prime 175 = 1049 :=
  primeStep_sound rank175 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness176 : claim 176 := witness 337 4 rank176 (by decide) (by decide +kernel)
private theorem rank177 : Nat.nth Nat.Prime 176 = 1051 :=
  primeStep_sound rank176 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness177 : claim 177 := witness 1350 6 rank177 (by decide) (by decide +kernel)
private theorem rank178 : Nat.nth Nat.Prime 177 = 1061 :=
  primeStep_sound rank177 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness178 : claim 178 := witness 321 4 rank178 (by decide) (by decide +kernel)
private theorem rank179 : Nat.nth Nat.Prime 178 = 1063 :=
  primeStep_sound rank178 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness179 : claim 179 := witness 318 4 rank179 (by decide) (by decide +kernel)
private theorem rank180 : Nat.nth Nat.Prime 179 = 1069 :=
  primeStep_sound rank179 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness180 : claim 180 := witness 715 5 rank180 (by decide) (by decide +kernel)
private theorem rank181 : Nat.nth Nat.Prime 180 = 1087 :=
  primeStep_sound rank180 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness181 : claim 181 := witness 344 4 rank181 (by decide) (by decide +kernel)
private theorem rank182 : Nat.nth Nat.Prime 181 = 1091 :=
  primeStep_sound rank181 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness182 : claim 182 := witness 341 4 rank182 (by decide) (by decide +kernel)
private theorem rank183 : Nat.nth Nat.Prime 182 = 1093 :=
  primeStep_sound rank182 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness183 : claim 183 := witness 322 4 rank183 (by decide) (by decide +kernel)
private theorem rank184 : Nat.nth Nat.Prime 183 = 1097 :=
  primeStep_sound rank183 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness184 : claim 184 := witness 1363 6 rank184 (by decide) (by decide +kernel)
private theorem rank185 : Nat.nth Nat.Prime 184 = 1103 :=
  primeStep_sound rank184 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness185 : claim 185 := witness 1409 6 rank185 (by decide) (by decide +kernel)
private theorem rank186 : Nat.nth Nat.Prime 185 = 1109 :=
  primeStep_sound rank185 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness186 : claim 186 := witness 688 5 rank186 (by decide) (by decide +kernel)
private theorem rank187 : Nat.nth Nat.Prime 186 = 1117 :=
  primeStep_sound rank186 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness187 : claim 187 := witness 1378 6 rank187 (by decide) (by decide +kernel)
private theorem rank188 : Nat.nth Nat.Prime 187 = 1123 :=
  primeStep_sound rank187 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness188 : claim 188 := witness 751 6 rank188 (by decide) (by decide +kernel)
private theorem rank189 : Nat.nth Nat.Prime 188 = 1129 :=
  primeStep_sound rank188 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness189 : claim 189 := witness 747 6 rank189 (by decide) (by decide +kernel)
private theorem rank190 : Nat.nth Nat.Prime 189 = 1151 :=
  primeStep_sound rank189 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness190 : claim 190 := witness 752 6 rank190 (by decide) (by decide +kernel)
private theorem rank191 : Nat.nth Nat.Prime 190 = 1153 :=
  primeStep_sound rank190 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness191 : claim 191 := witness 689 5 rank191 (by decide) (by decide +kernel)
private theorem rank192 : Nat.nth Nat.Prime 191 = 1163 :=
  primeStep_sound rank191 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness192 : claim 192 := witness 1485 7 rank192 (by decide) (by decide +kernel)
private theorem rank193 : Nat.nth Nat.Prime 192 = 1171 :=
  primeStep_sound rank192 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness193 : claim 193 := witness 360 4 rank193 (by decide) (by decide +kernel)
private theorem rank194 : Nat.nth Nat.Prime 193 = 1181 :=
  primeStep_sound rank193 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness194 : claim 194 := witness 1419 6 rank194 (by decide) (by decide +kernel)
private theorem rank195 : Nat.nth Nat.Prime 194 = 1187 :=
  primeStep_sound rank194 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness195 : claim 195 := witness 2639 7 rank195 (by decide) (by decide +kernel)
private theorem rank196 : Nat.nth Nat.Prime 195 = 1193 :=
  primeStep_sound rank195 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness196 : claim 196 := witness 2661 7 rank196 (by decide) (by decide +kernel)
private theorem rank197 : Nat.nth Nat.Prime 196 = 1201 :=
  primeStep_sound rank196 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness197 : claim 197 := witness 2640 7 rank197 (by decide) (by decide +kernel)
private theorem rank198 : Nat.nth Nat.Prime 197 = 1213 :=
  primeStep_sound rank197 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness198 : claim 198 := witness 1899 7 rank198 (by decide) (by decide +kernel)
private theorem rank199 : Nat.nth Nat.Prime 198 = 1217 :=
  primeStep_sound rank198 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness199 : claim 199 := witness 1557 7 rank199 (by decide) (by decide +kernel)
private theorem rank200 : Nat.nth Nat.Prime 199 = 1223 :=
  primeStep_sound rank199 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness200 : claim 200 := witness 758 6 rank200 (by decide) (by decide +kernel)
private theorem rank201 : Nat.nth Nat.Prime 200 = 1229 :=
  primeStep_sound rank200 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness201 : claim 201 := witness 403 5 rank201 (by decide) (by decide +kernel)
private theorem rank202 : Nat.nth Nat.Prime 201 = 1231 :=
  primeStep_sound rank201 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness202 : claim 202 := witness 3968 8 rank202 (by decide) (by decide +kernel)
private theorem rank203 : Nat.nth Nat.Prime 202 = 1237 :=
  primeStep_sound rank202 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness203 : claim 203 := witness 1622 7 rank203 (by decide) (by decide +kernel)
private theorem rank204 : Nat.nth Nat.Prime 203 = 1249 :=
  primeStep_sound rank203 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness204 : claim 204 := witness 787 6 rank204 (by decide) (by decide +kernel)
private theorem rank205 : Nat.nth Nat.Prime 204 = 1259 :=
  primeStep_sound rank204 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness205 : claim 205 := witness 399 5 rank205 (by decide) (by decide +kernel)
private theorem rank206 : Nat.nth Nat.Prime 205 = 1277 :=
  primeStep_sound rank205 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness206 : claim 206 := witness 1609 7 rank206 (by decide) (by decide +kernel)
private theorem rank207 : Nat.nth Nat.Prime 206 = 1279 :=
  primeStep_sound rank206 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness207 : claim 207 := witness 456 5 rank207 (by decide) (by decide +kernel)
private theorem rank208 : Nat.nth Nat.Prime 207 = 1283 :=
  primeStep_sound rank207 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness208 : claim 208 := witness 409 5 rank208 (by decide) (by decide +kernel)
private theorem rank209 : Nat.nth Nat.Prime 208 = 1289 :=
  primeStep_sound rank208 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness209 : claim 209 := witness 832 6 rank209 (by decide) (by decide +kernel)
private theorem rank210 : Nat.nth Nat.Prime 209 = 1291 :=
  primeStep_sound rank209 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness210 : claim 210 := witness 406 5 rank210 (by decide) (by decide +kernel)
private theorem rank211 : Nat.nth Nat.Prime 210 = 1297 :=
  primeStep_sound rank210 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness211 : claim 211 := witness 5302 8 rank211 (by decide) (by decide +kernel)
private theorem rank212 : Nat.nth Nat.Prime 211 = 1301 :=
  primeStep_sound rank211 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness212 : claim 212 := witness 433 5 rank212 (by decide) (by decide +kernel)
private theorem rank213 : Nat.nth Nat.Prime 212 = 1303 :=
  primeStep_sound rank212 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness213 : claim 213 := witness 4136 8 rank213 (by decide) (by decide +kernel)
private theorem rank214 : Nat.nth Nat.Prime 213 = 1307 :=
  primeStep_sound rank213 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness214 : claim 214 := witness 820 6 rank214 (by decide) (by decide +kernel)
private theorem rank215 : Nat.nth Nat.Prime 214 = 1319 :=
  primeStep_sound rank214 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness215 : claim 215 := witness 1649 7 rank215 (by decide) (by decide +kernel)
private theorem rank216 : Nat.nth Nat.Prime 215 = 1321 :=
  primeStep_sound rank215 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness216 : claim 216 := witness 871 6 rank216 (by decide) (by decide +kernel)
private theorem rank217 : Nat.nth Nat.Prime 216 = 1327 :=
  primeStep_sound rank216 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness217 : claim 217 := witness 1670 7 rank217 (by decide) (by decide +kernel)
private theorem rank218 : Nat.nth Nat.Prime 217 = 1361 :=
  primeStep_sound rank217 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness218 : claim 218 := witness 449 5 rank218 (by decide) (by decide +kernel)
private theorem rank219 : Nat.nth Nat.Prime 218 = 1367 :=
  primeStep_sound rank218 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness219 : claim 219 := witness 1759 7 rank219 (by decide) (by decide +kernel)
private theorem rank220 : Nat.nth Nat.Prime 219 = 1373 :=
  primeStep_sound rank219 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness220 : claim 220 := witness 445 5 rank220 (by decide) (by decide +kernel)
private theorem rank221 : Nat.nth Nat.Prime 220 = 1381 :=
  primeStep_sound rank220 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness221 : claim 221 := witness 2195 7 rank221 (by decide) (by decide +kernel)
private theorem rank222 : Nat.nth Nat.Prime 221 = 1399 :=
  primeStep_sound rank221 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness222 : claim 222 := witness 442 5 rank222 (by decide) (by decide +kernel)
private theorem rank223 : Nat.nth Nat.Prime 222 = 1409 :=
  primeStep_sound rank222 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness223 : claim 223 := witness 894 6 rank223 (by decide) (by decide +kernel)
private theorem rank224 : Nat.nth Nat.Prime 223 = 1423 :=
  primeStep_sound rank223 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness224 : claim 224 := witness 468 5 rank224 (by decide) (by decide +kernel)
private theorem rank225 : Nat.nth Nat.Prime 224 = 1427 :=
  primeStep_sound rank224 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness225 : claim 225 := witness 864 6 rank225 (by decide) (by decide +kernel)
private theorem rank226 : Nat.nth Nat.Prime 225 = 1429 :=
  primeStep_sound rank225 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness226 : claim 226 := witness 925 6 rank226 (by decide) (by decide +kernel)
private theorem rank227 : Nat.nth Nat.Prime 226 = 1433 :=
  primeStep_sound rank226 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness227 : claim 227 := witness 940 6 rank227 (by decide) (by decide +kernel)
private theorem rank228 : Nat.nth Nat.Prime 227 = 1439 :=
  primeStep_sound rank227 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness228 : claim 228 := witness 471 5 rank228 (by decide) (by decide +kernel)
private theorem rank229 : Nat.nth Nat.Prime 228 = 1447 :=
  primeStep_sound rank228 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness229 : claim 229 := witness 883 6 rank229 (by decide) (by decide +kernel)
private theorem rank230 : Nat.nth Nat.Prime 229 = 1451 :=
  primeStep_sound rank229 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness230 : claim 230 := witness 2304 7 rank230 (by decide) (by decide +kernel)
private theorem rank231 : Nat.nth Nat.Prime 230 = 1453 :=
  primeStep_sound rank230 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness231 : claim 231 := witness 472 5 rank231 (by decide) (by decide +kernel)
private theorem rank232 : Nat.nth Nat.Prime 231 = 1459 :=
  primeStep_sound rank231 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness232 : claim 232 := witness 1864 7 rank232 (by decide) (by decide +kernel)
private theorem rank233 : Nat.nth Nat.Prime 232 = 1471 :=
  primeStep_sound rank232 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness233 : claim 233 := witness 5145 8 rank233 (by decide) (by decide +kernel)
private theorem rank234 : Nat.nth Nat.Prime 233 = 1481 :=
  primeStep_sound rank233 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness234 : claim 234 := witness 936 6 rank234 (by decide) (by decide +kernel)
private theorem rank235 : Nat.nth Nat.Prime 234 = 1483 :=
  primeStep_sound rank234 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness235 : claim 235 := witness 949 6 rank235 (by decide) (by decide +kernel)
private theorem rank236 : Nat.nth Nat.Prime 235 = 1487 :=
  primeStep_sound rank235 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness236 : claim 236 := witness 467 5 rank236 (by decide) (by decide +kernel)
private theorem rank237 : Nat.nth Nat.Prime 236 = 1489 :=
  primeStep_sound rank236 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness237 : claim 237 := witness 448 5 rank237 (by decide) (by decide +kernel)
private theorem rank238 : Nat.nth Nat.Prime 237 = 1493 :=
  primeStep_sound rank237 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness238 : claim 238 := witness 513 5 rank238 (by decide) (by decide +kernel)
private theorem rank239 : Nat.nth Nat.Prime 238 = 1499 :=
  primeStep_sound rank238 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness239 : claim 239 := witness 6113 9 rank239 (by decide) (by decide +kernel)
private theorem rank240 : Nat.nth Nat.Prime 239 = 1511 :=
  primeStep_sound rank239 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness240 : claim 240 := witness 483 5 rank240 (by decide) (by decide +kernel)
private theorem rank241 : Nat.nth Nat.Prime 240 = 1523 :=
  primeStep_sound rank240 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness241 : claim 241 := witness 473 5 rank241 (by decide) (by decide +kernel)
private theorem rank242 : Nat.nth Nat.Prime 241 = 1531 :=
  primeStep_sound rank241 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness242 : claim 242 := witness 510 5 rank242 (by decide) (by decide +kernel)
private theorem rank243 : Nat.nth Nat.Prime 242 = 1543 :=
  primeStep_sound rank242 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness243 : claim 243 := witness 478 5 rank243 (by decide) (by decide +kernel)
private theorem rank244 : Nat.nth Nat.Prime 243 = 1549 :=
  primeStep_sound rank243 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness244 : claim 244 := witness 9198 9 rank244 (by decide) (by decide +kernel)
private theorem rank245 : Nat.nth Nat.Prime 244 = 1553 :=
  primeStep_sound rank244 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness245 : claim 245 := witness 493 5 rank245 (by decide) (by decide +kernel)
private theorem rank246 : Nat.nth Nat.Prime 245 = 1559 :=
  primeStep_sound rank245 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness246 : claim 246 := witness 2484 7 rank246 (by decide) (by decide +kernel)
private theorem rank247 : Nat.nth Nat.Prime 246 = 1567 :=
  primeStep_sound rank246 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness247 : claim 247 := witness 1013 6 rank247 (by decide) (by decide +kernel)
private theorem rank248 : Nat.nth Nat.Prime 247 = 1571 :=
  primeStep_sound rank247 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness248 : claim 248 := witness 499 5 rank248 (by decide) (by decide +kernel)
private theorem rank249 : Nat.nth Nat.Prime 248 = 1579 :=
  primeStep_sound rank248 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness249 : claim 249 := witness 496 5 rank249 (by decide) (by decide +kernel)
private theorem rank250 : Nat.nth Nat.Prime 249 = 1583 :=
  primeStep_sound rank249 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness250 : claim 250 := witness 477 5 rank250 (by decide) (by decide +kernel)
private theorem rank251 : Nat.nth Nat.Prime 250 = 1597 :=
  primeStep_sound rank250 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness251 : claim 251 := witness 2072 7 rank251 (by decide) (by decide +kernel)
private theorem rank252 : Nat.nth Nat.Prime 251 = 1601 :=
  primeStep_sound rank251 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness252 : claim 252 := witness 998 6 rank252 (by decide) (by decide +kernel)
private theorem rank253 : Nat.nth Nat.Prime 252 = 1607 :=
  primeStep_sound rank252 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness253 : claim 253 := witness 1050 6 rank253 (by decide) (by decide +kernel)
private theorem rank254 : Nat.nth Nat.Prime 253 = 1609 :=
  primeStep_sound rank253 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness254 : claim 254 := witness 482 5 rank254 (by decide) (by decide +kernel)
private theorem rank255 : Nat.nth Nat.Prime 254 = 1613 :=
  primeStep_sound rank254 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness255 : claim 255 := witness 1012 6 rank255 (by decide) (by decide +kernel)
private theorem rank256 : Nat.nth Nat.Prime 255 = 1619 :=
  primeStep_sound rank255 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness256 : claim 256 := witness 2596 7 rank256 (by decide) (by decide +kernel)
private theorem rank257 : Nat.nth Nat.Prime 256 = 1621 :=
  primeStep_sound rank256 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness257 : claim 257 := witness 480 5 rank257 (by decide) (by decide +kernel)
private theorem rank258 : Nat.nth Nat.Prime 257 = 1627 :=
  primeStep_sound rank257 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness258 : claim 258 := witness 1027 6 rank258 (by decide) (by decide +kernel)
private theorem rank259 : Nat.nth Nat.Prime 258 = 1637 :=
  primeStep_sound rank258 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness259 : claim 259 := witness 2626 7 rank259 (by decide) (by decide +kernel)
private theorem rank260 : Nat.nth Nat.Prime 259 = 1657 :=
  primeStep_sound rank259 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness260 : claim 260 := witness 2062 7 rank260 (by decide) (by decide +kernel)
private theorem rank261 : Nat.nth Nat.Prime 260 = 1663 :=
  primeStep_sound rank260 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness261 : claim 261 := witness 1093 6 rank261 (by decide) (by decide +kernel)
private theorem rank262 : Nat.nth Nat.Prime 261 = 1667 :=
  primeStep_sound rank261 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness262 : claim 262 := witness 527 5 rank262 (by decide) (by decide +kernel)
private theorem rank263 : Nat.nth Nat.Prime 262 = 1669 :=
  primeStep_sound rank262 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness263 : claim 263 := witness 8989 9 rank263 (by decide) (by decide +kernel)
private theorem rank264 : Nat.nth Nat.Prime 263 = 1693 :=
  primeStep_sound rank263 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness264 : claim 264 := witness 2128 7 rank264 (by decide) (by decide +kernel)
private theorem rank265 : Nat.nth Nat.Prime 264 = 1697 :=
  primeStep_sound rank264 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness265 : claim 265 := witness 2129 7 rank265 (by decide) (by decide +kernel)
private theorem rank266 : Nat.nth Nat.Prime 265 = 1699 :=
  primeStep_sound rank265 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness266 : claim 266 := witness 2691 7 rank266 (by decide) (by decide +kernel)
private theorem rank267 : Nat.nth Nat.Prime 266 = 1709 :=
  primeStep_sound rank266 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness267 : claim 267 := witness 549 5 rank267 (by decide) (by decide +kernel)
private theorem rank268 : Nat.nth Nat.Prime 267 = 1721 :=
  primeStep_sound rank267 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness268 : claim 268 := witness 539 5 rank268 (by decide) (by decide +kernel)
private theorem rank269 : Nat.nth Nat.Prime 268 = 1723 :=
  primeStep_sound rank268 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness269 : claim 269 := witness 1077 6 rank269 (by decide) (by decide +kernel)
private theorem rank270 : Nat.nth Nat.Prime 269 = 1733 :=
  primeStep_sound rank269 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness270 : claim 270 := witness 5994 9 rank270 (by decide) (by decide +kernel)
private theorem rank271 : Nat.nth Nat.Prime 270 = 1741 :=
  primeStep_sound rank270 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness271 : claim 271 := witness 538 5 rank271 (by decide) (by decide +kernel)
private theorem rank272 : Nat.nth Nat.Prime 271 = 1747 :=
  primeStep_sound rank271 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness272 : claim 272 := witness 534 5 rank272 (by decide) (by decide +kernel)
private theorem rank273 : Nat.nth Nat.Prime 272 = 1753 :=
  primeStep_sound rank272 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness273 : claim 273 := witness 2226 7 rank273 (by decide) (by decide +kernel)
private theorem rank274 : Nat.nth Nat.Prime 273 = 1759 :=
  primeStep_sound rank273 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness274 : claim 274 := witness 556 5 rank274 (by decide) (by decide +kernel)
private theorem rank275 : Nat.nth Nat.Prime 274 = 1777 :=
  primeStep_sound rank274 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness275 : claim 275 := witness 544 5 rank275 (by decide) (by decide +kernel)
private theorem rank276 : Nat.nth Nat.Prime 275 = 1783 :=
  primeStep_sound rank275 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness276 : claim 276 := witness 570 5 rank276 (by decide) (by decide +kernel)
private theorem rank277 : Nat.nth Nat.Prime 276 = 1787 :=
  primeStep_sound rank276 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness277 : claim 277 := witness 2231 7 rank277 (by decide) (by decide +kernel)
private theorem rank278 : Nat.nth Nat.Prime 277 = 1789 :=
  primeStep_sound rank277 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness278 : claim 278 := witness 530 5 rank278 (by decide) (by decide +kernel)
private theorem rank279 : Nat.nth Nat.Prime 278 = 1801 :=
  primeStep_sound rank278 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness279 : claim 279 := witness 558 5 rank279 (by decide) (by decide +kernel)
private theorem rank280 : Nat.nth Nat.Prime 279 = 1811 :=
  primeStep_sound rank279 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness280 : claim 280 := witness 4544 8 rank280 (by decide) (by decide +kernel)
private theorem rank281 : Nat.nth Nat.Prime 280 = 1823 :=
  primeStep_sound rank280 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness281 : claim 281 := witness 1182 6 rank281 (by decide) (by decide +kernel)
private theorem rank282 : Nat.nth Nat.Prime 281 = 1831 :=
  primeStep_sound rank281 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness282 : claim 282 := witness 1155 6 rank282 (by decide) (by decide +kernel)
private theorem rank283 : Nat.nth Nat.Prime 282 = 1847 :=
  primeStep_sound rank282 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness283 : claim 283 := witness 587 5 rank283 (by decide) (by decide +kernel)
private theorem rank284 : Nat.nth Nat.Prime 283 = 1861 :=
  primeStep_sound rank283 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness284 : claim 284 := witness 1255 6 rank284 (by decide) (by decide +kernel)
private theorem rank285 : Nat.nth Nat.Prime 284 = 1867 :=
  primeStep_sound rank284 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness285 : claim 285 := witness 2360 7 rank285 (by decide) (by decide +kernel)
private theorem rank286 : Nat.nth Nat.Prime 285 = 1871 :=
  primeStep_sound rank285 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness286 : claim 286 := witness 1154 6 rank286 (by decide) (by decide +kernel)
private theorem rank287 : Nat.nth Nat.Prime 286 = 1873 :=
  primeStep_sound rank286 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness287 : claim 287 := witness 606 5 rank287 (by decide) (by decide +kernel)
private theorem rank288 : Nat.nth Nat.Prime 287 = 1877 :=
  primeStep_sound rank287 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness288 : claim 288 := witness 637 5 rank288 (by decide) (by decide +kernel)
private theorem rank289 : Nat.nth Nat.Prime 288 = 1879 :=
  primeStep_sound rank288 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness289 : claim 289 := witness 4721 8 rank289 (by decide) (by decide +kernel)
private theorem rank290 : Nat.nth Nat.Prime 289 = 1889 :=
  primeStep_sound rank289 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness290 : claim 290 := witness 1220 6 rank290 (by decide) (by decide +kernel)
private theorem rank291 : Nat.nth Nat.Prime 290 = 1901 :=
  primeStep_sound rank290 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness291 : claim 291 := witness 629 5 rank291 (by decide) (by decide +kernel)
private theorem rank292 : Nat.nth Nat.Prime 291 = 1907 :=
  primeStep_sound rank291 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness292 : claim 292 := witness 1232 6 rank292 (by decide) (by decide +kernel)
private theorem rank293 : Nat.nth Nat.Prime 292 = 1913 :=
  primeStep_sound rank292 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness293 : claim 293 := witness 3116 8 rank293 (by decide) (by decide +kernel)
private theorem rank294 : Nat.nth Nat.Prime 293 = 1931 :=
  primeStep_sound rank293 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness294 : claim 294 := witness 1224 6 rank294 (by decide) (by decide +kernel)
private theorem rank295 : Nat.nth Nat.Prime 294 = 1933 :=
  primeStep_sound rank294 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness295 : claim 295 := witness 1195 6 rank295 (by decide) (by decide +kernel)
private theorem rank296 : Nat.nth Nat.Prime 295 = 1949 :=
  primeStep_sound rank295 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness296 : claim 296 := witness 619 5 rank296 (by decide) (by decide +kernel)
private theorem rank297 : Nat.nth Nat.Prime 296 = 1951 :=
  primeStep_sound rank296 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness297 : claim 297 := witness 602 5 rank297 (by decide) (by decide +kernel)
private theorem rank298 : Nat.nth Nat.Prime 297 = 1973 :=
  primeStep_sound rank297 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness298 : claim 298 := witness 653 5 rank298 (by decide) (by decide +kernel)
private theorem rank299 : Nat.nth Nat.Prime 298 = 1979 :=
  primeStep_sound rank298 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness299 : claim 299 := witness 1244 6 rank299 (by decide) (by decide +kernel)
private theorem rank300 : Nat.nth Nat.Prime 299 = 1987 :=
  primeStep_sound rank299 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness300 : claim 300 := witness 1261 6 rank300 (by decide) (by decide +kernel)
private theorem rank301 : Nat.nth Nat.Prime 300 = 1993 :=
  primeStep_sound rank300 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness301 : claim 301 := witness 3221 8 rank301 (by decide) (by decide +kernel)
private theorem rank302 : Nat.nth Nat.Prime 301 = 1997 :=
  primeStep_sound rank301 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness302 : claim 302 := witness 675 5 rank302 (by decide) (by decide +kernel)
private theorem rank303 : Nat.nth Nat.Prime 302 = 1999 :=
  primeStep_sound rank302 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness303 : claim 303 := witness 2554 7 rank303 (by decide) (by decide +kernel)
private theorem rank304 : Nat.nth Nat.Prime 303 = 2003 :=
  primeStep_sound rank303 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness304 : claim 304 := witness 1242 6 rank304 (by decide) (by decide +kernel)
private theorem rank305 : Nat.nth Nat.Prime 304 = 2011 :=
  primeStep_sound rank304 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness305 : claim 305 := witness 6993 9 rank305 (by decide) (by decide +kernel)
private theorem rank306 : Nat.nth Nat.Prime 305 = 2017 :=
  primeStep_sound rank305 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness306 : claim 306 := witness 672 5 rank306 (by decide) (by decide +kernel)
private theorem rank307 : Nat.nth Nat.Prime 306 = 2027 :=
  primeStep_sound rank306 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness307 : claim 307 := witness 3180 8 rank307 (by decide) (by decide +kernel)
private theorem rank308 : Nat.nth Nat.Prime 307 = 2029 :=
  primeStep_sound rank307 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness308 : claim 308 := witness 3197 8 rank308 (by decide) (by decide +kernel)
private theorem rank309 : Nat.nth Nat.Prime 308 = 2039 :=
  primeStep_sound rank308 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness309 : claim 309 := witness 3242 8 rank309 (by decide) (by decide +kernel)
private theorem rank310 : Nat.nth Nat.Prime 309 = 2053 :=
  primeStep_sound rank309 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness310 : claim 310 := witness 1319 6 rank310 (by decide) (by decide +kernel)
private theorem rank311 : Nat.nth Nat.Prime 310 = 2063 :=
  primeStep_sound rank310 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness311 : claim 311 := witness 1324 6 rank311 (by decide) (by decide +kernel)
private theorem rank312 : Nat.nth Nat.Prime 311 = 2069 :=
  primeStep_sound rank311 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness312 : claim 312 := witness 699 5 rank312 (by decide) (by decide +kernel)
private theorem rank313 : Nat.nth Nat.Prime 312 = 2081 :=
  primeStep_sound rank312 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness313 : claim 313 := witness 2637 7 rank313 (by decide) (by decide +kernel)
private theorem rank314 : Nat.nth Nat.Prime 313 = 2083 :=
  primeStep_sound rank313 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness314 : claim 314 := witness 1311 6 rank314 (by decide) (by decide +kernel)
private theorem rank315 : Nat.nth Nat.Prime 314 = 2087 :=
  primeStep_sound rank314 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness315 : claim 315 := witness 663 5 rank315 (by decide) (by decide +kernel)
private theorem rank316 : Nat.nth Nat.Prime 315 = 2089 :=
  primeStep_sound rank315 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness316 : claim 316 := witness 1307 6 rank316 (by decide) (by decide +kernel)
private theorem rank317 : Nat.nth Nat.Prime 316 = 2099 :=
  primeStep_sound rank316 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness317 : claim 317 := witness 3306 8 rank317 (by decide) (by decide +kernel)
private theorem rank318 : Nat.nth Nat.Prime 317 = 2111 :=
  primeStep_sound rank317 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness318 : claim 318 := witness 7248 9 rank318 (by decide) (by decide +kernel)
private theorem rank319 : Nat.nth Nat.Prime 318 = 2113 :=
  primeStep_sound rank318 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness319 : claim 319 := witness 662 5 rank319 (by decide) (by decide +kernel)
private theorem rank320 : Nat.nth Nat.Prime 319 = 2129 :=
  primeStep_sound rank319 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness320 : claim 320 := witness 661 5 rank320 (by decide) (by decide +kernel)
private theorem rank321 : Nat.nth Nat.Prime 320 = 2131 :=
  primeStep_sound rank320 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness321 : claim 321 := witness 2730 7 rank321 (by decide) (by decide +kernel)
private theorem rank322 : Nat.nth Nat.Prime 321 = 2137 :=
  primeStep_sound rank321 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness322 : claim 322 := witness 1347 6 rank322 (by decide) (by decide +kernel)
private theorem rank323 : Nat.nth Nat.Prime 322 = 2141 :=
  primeStep_sound rank322 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness323 : claim 323 := witness 2677 7 rank323 (by decide) (by decide +kernel)
private theorem rank324 : Nat.nth Nat.Prime 323 = 2143 :=
  primeStep_sound rank323 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness324 : claim 324 := witness 2716 7 rank324 (by decide) (by decide +kernel)
private theorem rank325 : Nat.nth Nat.Prime 324 = 2153 :=
  primeStep_sound rank324 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness325 : claim 325 := witness 1312 6 rank325 (by decide) (by decide +kernel)
private theorem rank326 : Nat.nth Nat.Prime 325 = 2161 :=
  primeStep_sound rank325 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness326 : claim 326 := witness 708 5 rank326 (by decide) (by decide +kernel)
private theorem rank327 : Nat.nth Nat.Prime 326 = 2179 :=
  primeStep_sound rank326 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness327 : claim 327 := witness 6864 9 rank327 (by decide) (by decide +kernel)
private theorem rank328 : Nat.nth Nat.Prime 327 = 2203 :=
  primeStep_sound rank327 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness328 : claim 328 := witness 1393 6 rank328 (by decide) (by decide +kernel)
private theorem rank329 : Nat.nth Nat.Prime 328 = 2207 :=
  primeStep_sound rank328 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness329 : claim 329 := witness 2859 7 rank329 (by decide) (by decide +kernel)
private theorem rank330 : Nat.nth Nat.Prime 329 = 2213 :=
  primeStep_sound rank329 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness330 : claim 330 := witness 9109 9 rank330 (by decide) (by decide +kernel)
private theorem rank331 : Nat.nth Nat.Prime 330 = 2221 :=
  primeStep_sound rank330 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness331 : claim 331 := witness 704 5 rank331 (by decide) (by decide +kernel)
private theorem rank332 : Nat.nth Nat.Prime 331 = 2237 :=
  primeStep_sound rank331 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness332 : claim 332 := witness 709 5 rank332 (by decide) (by decide +kernel)
private theorem rank333 : Nat.nth Nat.Prime 332 = 2239 :=
  primeStep_sound rank332 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness333 : claim 333 := witness 722 5 rank333 (by decide) (by decide +kernel)
private theorem rank334 : Nat.nth Nat.Prime 333 = 2243 :=
  primeStep_sound rank333 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness334 : claim 334 := witness 749 6 rank334 (by decide) (by decide +kernel)
private theorem rank335 : Nat.nth Nat.Prime 334 = 2251 :=
  primeStep_sound rank334 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness335 : claim 335 := witness 2854 7 rank335 (by decide) (by decide +kernel)
private theorem rank336 : Nat.nth Nat.Prime 335 = 2267 :=
  primeStep_sound rank335 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness336 : claim 336 := witness 723 5 rank336 (by decide) (by decide +kernel)
private theorem rank337 : Nat.nth Nat.Prime 336 = 2269 :=
  primeStep_sound rank336 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness337 : claim 337 := witness 5006 8 rank337 (by decide) (by decide +kernel)
private theorem rank338 : Nat.nth Nat.Prime 337 = 2273 :=
  primeStep_sound rank337 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness338 : claim 338 := witness 721 5 rank338 (by decide) (by decide +kernel)
private theorem rank339 : Nat.nth Nat.Prime 338 = 2281 :=
  primeStep_sound rank338 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness339 : claim 339 := witness 736 6 rank339 (by decide) (by decide +kernel)
private theorem rank340 : Nat.nth Nat.Prime 339 = 2287 :=
  primeStep_sound rank339 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness340 : claim 340 := witness 1457 6 rank340 (by decide) (by decide +kernel)
private theorem rank341 : Nat.nth Nat.Prime 340 = 2293 :=
  primeStep_sound rank340 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness341 : claim 341 := witness 1441 6 rank341 (by decide) (by decide +kernel)
private theorem rank342 : Nat.nth Nat.Prime 341 = 2297 :=
  primeStep_sound rank341 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness342 : claim 342 := witness 743 6 rank342 (by decide) (by decide +kernel)
private theorem rank343 : Nat.nth Nat.Prime 342 = 2309 :=
  primeStep_sound rank342 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness343 : claim 343 := witness 703 5 rank343 (by decide) (by decide +kernel)
private theorem rank344 : Nat.nth Nat.Prime 343 = 2311 :=
  primeStep_sound rank343 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness344 : claim 344 := witness 1435 6 rank344 (by decide) (by decide +kernel)
private theorem rank345 : Nat.nth Nat.Prime 344 = 2333 :=
  primeStep_sound rank344 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness345 : claim 345 := witness 3684 8 rank345 (by decide) (by decide +kernel)
private theorem rank346 : Nat.nth Nat.Prime 345 = 2339 :=
  primeStep_sound rank345 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness346 : claim 346 := witness 1418 6 rank346 (by decide) (by decide +kernel)
private theorem rank347 : Nat.nth Nat.Prime 346 = 2341 :=
  primeStep_sound rank346 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness347 : claim 347 := witness 750 6 rank347 (by decide) (by decide +kernel)
private theorem rank348 : Nat.nth Nat.Prime 347 = 2347 :=
  primeStep_sound rank347 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness348 : claim 348 := witness 764 6 rank348 (by decide) (by decide +kernel)
private theorem rank349 : Nat.nth Nat.Prime 348 = 2351 :=
  primeStep_sound rank348 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness349 : claim 349 := witness 1480 7 rank349 (by decide) (by decide +kernel)
private theorem rank350 : Nat.nth Nat.Prime 349 = 2357 :=
  primeStep_sound rank349 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness350 : claim 350 := witness 3748 8 rank350 (by decide) (by decide +kernel)
private theorem rank351 : Nat.nth Nat.Prime 350 = 2371 :=
  primeStep_sound rank350 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness351 : claim 351 := witness 1527 7 rank351 (by decide) (by decide +kernel)
private theorem rank352 : Nat.nth Nat.Prime 351 = 2377 :=
  primeStep_sound rank351 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness352 : claim 352 := witness 1523 7 rank352 (by decide) (by decide +kernel)
private theorem rank353 : Nat.nth Nat.Prime 352 = 2381 :=
  primeStep_sound rank352 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness353 : claim 353 := witness 757 6 rank353 (by decide) (by decide +kernel)
private theorem rank354 : Nat.nth Nat.Prime 353 = 2383 :=
  primeStep_sound rank353 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness354 : claim 354 := witness 5260 8 rank354 (by decide) (by decide +kernel)
private theorem rank355 : Nat.nth Nat.Prime 354 = 2389 :=
  primeStep_sound rank354 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness355 : claim 355 := witness 1503 7 rank355 (by decide) (by decide +kernel)
private theorem rank356 : Nat.nth Nat.Prime 355 = 2393 :=
  primeStep_sound rank355 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness356 : claim 356 := witness 753 6 rank356 (by decide) (by decide +kernel)
private theorem rank357 : Nat.nth Nat.Prime 356 = 2399 :=
  primeStep_sound rank356 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness357 : claim 357 := witness 3752 8 rank357 (by decide) (by decide +kernel)
private theorem rank358 : Nat.nth Nat.Prime 357 = 2411 :=
  primeStep_sound rank357 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness358 : claim 358 := witness 1532 7 rank358 (by decide) (by decide +kernel)
private theorem rank359 : Nat.nth Nat.Prime 358 = 2417 :=
  primeStep_sound rank358 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness359 : claim 359 := witness 775 6 rank359 (by decide) (by decide +kernel)
private theorem rank360 : Nat.nth Nat.Prime 359 = 2423 :=
  primeStep_sound rank359 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness360 : claim 360 := witness 3045 8 rank360 (by decide) (by decide +kernel)
private theorem rank361 : Nat.nth Nat.Prime 360 = 2437 :=
  primeStep_sound rank360 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness361 : claim 361 := witness 770 6 rank361 (by decide) (by decide +kernel)
private theorem rank362 : Nat.nth Nat.Prime 361 = 2441 :=
  primeStep_sound rank361 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness362 : claim 362 := witness 8452 9 rank362 (by decide) (by decide +kernel)
private theorem rank363 : Nat.nth Nat.Prime 362 = 2447 :=
  primeStep_sound rank362 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness363 : claim 363 := witness 3091 8 rank363 (by decide) (by decide +kernel)
private theorem rank364 : Nat.nth Nat.Prime 363 = 2459 :=
  primeStep_sound rank363 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness364 : claim 364 := witness 1558 7 rank364 (by decide) (by decide +kernel)
private theorem rank365 : Nat.nth Nat.Prime 364 = 2467 :=
  primeStep_sound rank364 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness365 : claim 365 := witness 768 6 rank365 (by decide) (by decide +kernel)
private theorem rank366 : Nat.nth Nat.Prime 365 = 2473 :=
  primeStep_sound rank365 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness366 : claim 366 := witness 3132 8 rank366 (by decide) (by decide +kernel)
private theorem rank367 : Nat.nth Nat.Prime 366 = 2477 :=
  primeStep_sound rank366 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness367 : claim 367 := witness 1594 7 rank367 (by decide) (by decide +kernel)
private theorem rank368 : Nat.nth Nat.Prime 367 = 2503 :=
  primeStep_sound rank367 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness368 : claim 368 := witness 780 6 rank368 (by decide) (by decide +kernel)
private theorem rank369 : Nat.nth Nat.Prime 368 = 2521 :=
  primeStep_sound rank368 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness369 : claim 369 := witness 8016 9 rank369 (by decide) (by decide +kernel)
private theorem rank370 : Nat.nth Nat.Prime 369 = 2531 :=
  primeStep_sound rank369 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness370 : claim 370 := witness 17655 10 rank370 (by decide) (by decide +kernel)
private theorem rank371 : Nat.nth Nat.Prime 370 = 2539 :=
  primeStep_sound rank370 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness371 : claim 371 := witness 822 6 rank371 (by decide) (by decide +kernel)
private theorem rank372 : Nat.nth Nat.Prime 371 = 2543 :=
  primeStep_sound rank371 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness372 : claim 372 := witness 781 6 rank372 (by decide) (by decide +kernel)
private theorem rank373 : Nat.nth Nat.Prime 372 = 2549 :=
  primeStep_sound rank372 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness373 : claim 373 := witness 1570 7 rank373 (by decide) (by decide +kernel)
private theorem rank374 : Nat.nth Nat.Prime 373 = 2551 :=
  primeStep_sound rank373 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness374 : claim 374 := witness 814 6 rank374 (by decide) (by decide +kernel)
private theorem rank375 : Nat.nth Nat.Prime 374 = 2557 :=
  primeStep_sound rank374 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness375 : claim 375 := witness 810 6 rank375 (by decide) (by decide +kernel)
private theorem rank376 : Nat.nth Nat.Prime 375 = 2579 :=
  primeStep_sound rank375 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness376 : claim 376 := witness 1656 7 rank376 (by decide) (by decide +kernel)
private theorem rank377 : Nat.nth Nat.Prime 376 = 2591 :=
  primeStep_sound rank376 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness377 : claim 377 := witness 843 6 rank377 (by decide) (by decide +kernel)
private theorem rank378 : Nat.nth Nat.Prime 377 = 2593 :=
  primeStep_sound rank377 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness378 : claim 378 := witness 1655 7 rank378 (by decide) (by decide +kernel)
private theorem rank379 : Nat.nth Nat.Prime 378 = 2609 :=
  primeStep_sound rank378 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness379 : claim 379 := witness 831 6 rank379 (by decide) (by decide +kernel)
private theorem rank380 : Nat.nth Nat.Prime 379 = 2617 :=
  primeStep_sound rank379 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness380 : claim 380 := witness 848 6 rank380 (by decide) (by decide +kernel)
private theorem rank381 : Nat.nth Nat.Prime 380 = 2621 :=
  primeStep_sound rank380 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness381 : claim 381 := witness 3327 8 rank381 (by decide) (by decide +kernel)
private theorem rank382 : Nat.nth Nat.Prime 381 = 2633 :=
  primeStep_sound rank381 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness382 : claim 382 := witness 847 6 rank382 (by decide) (by decide +kernel)
private theorem rank383 : Nat.nth Nat.Prime 382 = 2647 :=
  primeStep_sound rank382 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness383 : claim 383 := witness 3310 8 rank383 (by decide) (by decide +kernel)
private theorem rank384 : Nat.nth Nat.Prime 383 = 2657 :=
  primeStep_sound rank383 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness384 : claim 384 := witness 4272 8 rank384 (by decide) (by decide +kernel)
private theorem rank385 : Nat.nth Nat.Prime 384 = 2659 :=
  primeStep_sound rank384 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness385 : claim 385 := witness 8380 9 rank385 (by decide) (by decide +kernel)
private theorem rank386 : Nat.nth Nat.Prime 385 = 2663 :=
  primeStep_sound rank385 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness386 : claim 386 := witness 795 6 rank386 (by decide) (by decide +kernel)
private theorem rank387 : Nat.nth Nat.Prime 386 = 2671 :=
  primeStep_sound rank386 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness387 : claim 387 := witness 3324 8 rank387 (by decide) (by decide +kernel)
private theorem rank388 : Nat.nth Nat.Prime 387 = 2677 :=
  primeStep_sound rank387 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness388 : claim 388 := witness 3320 8 rank388 (by decide) (by decide +kernel)
private theorem rank389 : Nat.nth Nat.Prime 388 = 2683 :=
  primeStep_sound rank388 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness389 : claim 389 := witness 834 6 rank389 (by decide) (by decide +kernel)
private theorem rank390 : Nat.nth Nat.Prime 389 = 2687 :=
  primeStep_sound rank389 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness390 : claim 390 := witness 829 6 rank390 (by decide) (by decide +kernel)
private theorem rank391 : Nat.nth Nat.Prime 390 = 2689 :=
  primeStep_sound rank390 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness391 : claim 391 := witness 1741 7 rank391 (by decide) (by decide +kernel)
private theorem rank392 : Nat.nth Nat.Prime 391 = 2693 :=
  primeStep_sound rank391 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness392 : claim 392 := witness 839 6 rank392 (by decide) (by decide +kernel)
private theorem rank393 : Nat.nth Nat.Prime 392 = 2699 :=
  primeStep_sound rank392 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness393 : claim 393 := witness 3397 8 rank393 (by decide) (by decide +kernel)
private theorem rank394 : Nat.nth Nat.Prime 393 = 2707 :=
  primeStep_sound rank393 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness394 : claim 394 := witness 1711 7 rank394 (by decide) (by decide +kernel)
private theorem rank395 : Nat.nth Nat.Prime 394 = 2711 :=
  primeStep_sound rank394 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness395 : claim 395 := witness 3447 8 rank395 (by decide) (by decide +kernel)
private theorem rank396 : Nat.nth Nat.Prime 395 = 2713 :=
  primeStep_sound rank395 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness396 : claim 396 := witness 4301 8 rank396 (by decide) (by decide +kernel)
private theorem rank397 : Nat.nth Nat.Prime 396 = 2719 :=
  primeStep_sound rank396 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness397 : claim 397 := witness 828 6 rank397 (by decide) (by decide +kernel)
private theorem rank398 : Nat.nth Nat.Prime 397 = 2729 :=
  primeStep_sound rank397 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness398 : claim 398 := witness 1720 7 rank398 (by decide) (by decide +kernel)
private theorem rank399 : Nat.nth Nat.Prime 398 = 2731 :=
  primeStep_sound rank398 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness399 : claim 399 := witness 1737 7 rank399 (by decide) (by decide +kernel)
private theorem rank400 : Nat.nth Nat.Prime 399 = 2741 :=
  primeStep_sound rank399 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness400 : claim 400 := witness 877 6 rank400 (by decide) (by decide +kernel)
private theorem rank401 : Nat.nth Nat.Prime 400 = 2749 :=
  primeStep_sound rank400 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness401 : claim 401 := witness 868 6 rank401 (by decide) (by decide +kernel)
private theorem rank402 : Nat.nth Nat.Prime 401 = 2753 :=
  primeStep_sound rank401 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness402 : claim 402 := witness 1754 7 rank402 (by decide) (by decide +kernel)
private theorem rank403 : Nat.nth Nat.Prime 402 = 2767 :=
  primeStep_sound rank402 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness403 : claim 403 := witness 1713 7 rank403 (by decide) (by decide +kernel)
private theorem rank404 : Nat.nth Nat.Prime 403 = 2777 :=
  primeStep_sound rank403 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness404 : claim 404 := witness 6255 9 rank404 (by decide) (by decide +kernel)
private theorem rank405 : Nat.nth Nat.Prime 404 = 2789 :=
  primeStep_sound rank404 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness405 : claim 405 := witness 885 6 rank405 (by decide) (by decide +kernel)
private theorem rank406 : Nat.nth Nat.Prime 405 = 2791 :=
  primeStep_sound rank405 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness406 : claim 406 := witness 1763 7 rank406 (by decide) (by decide +kernel)
private theorem rank407 : Nat.nth Nat.Prime 406 = 2797 :=
  primeStep_sound rank406 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness407 : claim 407 := witness 3660 8 rank407 (by decide) (by decide +kernel)

private theorem block0 (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 32) : claim n := by
  interval_cases n
  · exact witness3
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13
  · exact witness14
  · exact witness15
  · exact witness16
  · exact witness17
  · exact witness18
  · exact witness19
  · exact witness20
  · exact witness21
  · exact witness22
  · exact witness23
  · exact witness24
  · exact witness25
  · exact witness26
  · exact witness27
  · exact witness28
  · exact witness29
  · exact witness30
  · exact witness31
  · exact witness32

private theorem block1 (n : ℕ) (hl : 33 ≤ n) (hu : n ≤ 62) : claim n := by
  interval_cases n
  · exact witness33
  · exact witness34
  · exact witness35
  · exact witness36
  · exact witness37
  · exact witness38
  · exact witness39
  · exact witness40
  · exact witness41
  · exact witness42
  · exact witness43
  · exact witness44
  · exact witness45
  · exact witness46
  · exact witness47
  · exact witness48
  · exact witness49
  · exact witness50
  · exact witness51
  · exact witness52
  · exact witness53
  · exact witness54
  · exact witness55
  · exact witness56
  · exact witness57
  · exact witness58
  · exact witness59
  · exact witness60
  · exact witness61
  · exact witness62

private theorem block2 (n : ℕ) (hl : 63 ≤ n) (hu : n ≤ 92) : claim n := by
  interval_cases n
  · exact witness63
  · exact witness64
  · exact witness65
  · exact witness66
  · exact witness67
  · exact witness68
  · exact witness69
  · exact witness70
  · exact witness71
  · exact witness72
  · exact witness73
  · exact witness74
  · exact witness75
  · exact witness76
  · exact witness77
  · exact witness78
  · exact witness79
  · exact witness80
  · exact witness81
  · exact witness82
  · exact witness83
  · exact witness84
  · exact witness85
  · exact witness86
  · exact witness87
  · exact witness88
  · exact witness89
  · exact witness90
  · exact witness91
  · exact witness92

private theorem block3 (n : ℕ) (hl : 93 ≤ n) (hu : n ≤ 122) : claim n := by
  interval_cases n
  · exact witness93
  · exact witness94
  · exact witness95
  · exact witness96
  · exact witness97
  · exact witness98
  · exact witness99
  · exact witness100
  · exact witness101
  · exact witness102
  · exact witness103
  · exact witness104
  · exact witness105
  · exact witness106
  · exact witness107
  · exact witness108
  · exact witness109
  · exact witness110
  · exact witness111
  · exact witness112
  · exact witness113
  · exact witness114
  · exact witness115
  · exact witness116
  · exact witness117
  · exact witness118
  · exact witness119
  · exact witness120
  · exact witness121
  · exact witness122

private theorem block4 (n : ℕ) (hl : 123 ≤ n) (hu : n ≤ 152) : claim n := by
  interval_cases n
  · exact witness123
  · exact witness124
  · exact witness125
  · exact witness126
  · exact witness127
  · exact witness128
  · exact witness129
  · exact witness130
  · exact witness131
  · exact witness132
  · exact witness133
  · exact witness134
  · exact witness135
  · exact witness136
  · exact witness137
  · exact witness138
  · exact witness139
  · exact witness140
  · exact witness141
  · exact witness142
  · exact witness143
  · exact witness144
  · exact witness145
  · exact witness146
  · exact witness147
  · exact witness148
  · exact witness149
  · exact witness150
  · exact witness151
  · exact witness152

private theorem block5 (n : ℕ) (hl : 153 ≤ n) (hu : n ≤ 182) : claim n := by
  interval_cases n
  · exact witness153
  · exact witness154
  · exact witness155
  · exact witness156
  · exact witness157
  · exact witness158
  · exact witness159
  · exact witness160
  · exact witness161
  · exact witness162
  · exact witness163
  · exact witness164
  · exact witness165
  · exact witness166
  · exact witness167
  · exact witness168
  · exact witness169
  · exact witness170
  · exact witness171
  · exact witness172
  · exact witness173
  · exact witness174
  · exact witness175
  · exact witness176
  · exact witness177
  · exact witness178
  · exact witness179
  · exact witness180
  · exact witness181
  · exact witness182

private theorem block6 (n : ℕ) (hl : 183 ≤ n) (hu : n ≤ 212) : claim n := by
  interval_cases n
  · exact witness183
  · exact witness184
  · exact witness185
  · exact witness186
  · exact witness187
  · exact witness188
  · exact witness189
  · exact witness190
  · exact witness191
  · exact witness192
  · exact witness193
  · exact witness194
  · exact witness195
  · exact witness196
  · exact witness197
  · exact witness198
  · exact witness199
  · exact witness200
  · exact witness201
  · exact witness202
  · exact witness203
  · exact witness204
  · exact witness205
  · exact witness206
  · exact witness207
  · exact witness208
  · exact witness209
  · exact witness210
  · exact witness211
  · exact witness212

private theorem block7 (n : ℕ) (hl : 213 ≤ n) (hu : n ≤ 242) : claim n := by
  interval_cases n
  · exact witness213
  · exact witness214
  · exact witness215
  · exact witness216
  · exact witness217
  · exact witness218
  · exact witness219
  · exact witness220
  · exact witness221
  · exact witness222
  · exact witness223
  · exact witness224
  · exact witness225
  · exact witness226
  · exact witness227
  · exact witness228
  · exact witness229
  · exact witness230
  · exact witness231
  · exact witness232
  · exact witness233
  · exact witness234
  · exact witness235
  · exact witness236
  · exact witness237
  · exact witness238
  · exact witness239
  · exact witness240
  · exact witness241
  · exact witness242

private theorem block8 (n : ℕ) (hl : 243 ≤ n) (hu : n ≤ 272) : claim n := by
  interval_cases n
  · exact witness243
  · exact witness244
  · exact witness245
  · exact witness246
  · exact witness247
  · exact witness248
  · exact witness249
  · exact witness250
  · exact witness251
  · exact witness252
  · exact witness253
  · exact witness254
  · exact witness255
  · exact witness256
  · exact witness257
  · exact witness258
  · exact witness259
  · exact witness260
  · exact witness261
  · exact witness262
  · exact witness263
  · exact witness264
  · exact witness265
  · exact witness266
  · exact witness267
  · exact witness268
  · exact witness269
  · exact witness270
  · exact witness271
  · exact witness272

private theorem block9 (n : ℕ) (hl : 273 ≤ n) (hu : n ≤ 302) : claim n := by
  interval_cases n
  · exact witness273
  · exact witness274
  · exact witness275
  · exact witness276
  · exact witness277
  · exact witness278
  · exact witness279
  · exact witness280
  · exact witness281
  · exact witness282
  · exact witness283
  · exact witness284
  · exact witness285
  · exact witness286
  · exact witness287
  · exact witness288
  · exact witness289
  · exact witness290
  · exact witness291
  · exact witness292
  · exact witness293
  · exact witness294
  · exact witness295
  · exact witness296
  · exact witness297
  · exact witness298
  · exact witness299
  · exact witness300
  · exact witness301
  · exact witness302

private theorem block10 (n : ℕ) (hl : 303 ≤ n) (hu : n ≤ 332) : claim n := by
  interval_cases n
  · exact witness303
  · exact witness304
  · exact witness305
  · exact witness306
  · exact witness307
  · exact witness308
  · exact witness309
  · exact witness310
  · exact witness311
  · exact witness312
  · exact witness313
  · exact witness314
  · exact witness315
  · exact witness316
  · exact witness317
  · exact witness318
  · exact witness319
  · exact witness320
  · exact witness321
  · exact witness322
  · exact witness323
  · exact witness324
  · exact witness325
  · exact witness326
  · exact witness327
  · exact witness328
  · exact witness329
  · exact witness330
  · exact witness331
  · exact witness332

private theorem block11 (n : ℕ) (hl : 333 ≤ n) (hu : n ≤ 362) : claim n := by
  interval_cases n
  · exact witness333
  · exact witness334
  · exact witness335
  · exact witness336
  · exact witness337
  · exact witness338
  · exact witness339
  · exact witness340
  · exact witness341
  · exact witness342
  · exact witness343
  · exact witness344
  · exact witness345
  · exact witness346
  · exact witness347
  · exact witness348
  · exact witness349
  · exact witness350
  · exact witness351
  · exact witness352
  · exact witness353
  · exact witness354
  · exact witness355
  · exact witness356
  · exact witness357
  · exact witness358
  · exact witness359
  · exact witness360
  · exact witness361
  · exact witness362

private theorem block12 (n : ℕ) (hl : 363 ≤ n) (hu : n ≤ 392) : claim n := by
  interval_cases n
  · exact witness363
  · exact witness364
  · exact witness365
  · exact witness366
  · exact witness367
  · exact witness368
  · exact witness369
  · exact witness370
  · exact witness371
  · exact witness372
  · exact witness373
  · exact witness374
  · exact witness375
  · exact witness376
  · exact witness377
  · exact witness378
  · exact witness379
  · exact witness380
  · exact witness381
  · exact witness382
  · exact witness383
  · exact witness384
  · exact witness385
  · exact witness386
  · exact witness387
  · exact witness388
  · exact witness389
  · exact witness390
  · exact witness391
  · exact witness392

private theorem block13 (n : ℕ) (hl : 393 ≤ n) (hu : n ≤ 407) : claim n := by
  interval_cases n
  · exact witness393
  · exact witness394
  · exact witness395
  · exact witness396
  · exact witness397
  · exact witness398
  · exact witness399
  · exact witness400
  · exact witness401
  · exact witness402
  · exact witness403
  · exact witness404
  · exact witness405
  · exact witness406
  · exact witness407

theorem OMA.solution : OMA.R_oeis_a252668_R1_H1_R1.H1 := by
  intro n hn hu
  obtain ⟨j, hj, hl, hh⟩ : ∃ j ≤ 13,
      3 + j * 30 ≤ n ∧ n < 3 + (j + 1) * 30 :=
    ⟨(n - 3) / 30, by omega, by omega, by omega⟩
  interval_cases j
  · exact block0 n (by omega) (by omega)
  · exact block1 n (by omega) (by omega)
  · exact block2 n (by omega) (by omega)
  · exact block3 n (by omega) (by omega)
  · exact block4 n (by omega) (by omega)
  · exact block5 n (by omega) (by omega)
  · exact block6 n (by omega) (by omega)
  · exact block7 n (by omega) (by omega)
  · exact block8 n (by omega) (by omega)
  · exact block9 n (by omega) (by omega)
  · exact block10 n (by omega) (by omega)
  · exact block11 n (by omega) (by omega)
  · exact block12 n (by omega) (by omega)
  · exact block13 n (by omega) (by omega)
