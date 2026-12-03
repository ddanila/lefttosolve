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
private theorem rank4 : Nat.nth Nat.Prime 3 = 7 :=
  primeStep_sound rank3 (by decide +kernel)
private theorem rank5 : Nat.nth Nat.Prime 4 = 11 :=
  primeStep_sound rank4 (by decide +kernel)
private theorem rank6 : Nat.nth Nat.Prime 5 = 13 :=
  primeStep_sound rank5 (by decide +kernel)
private theorem rank7 : Nat.nth Nat.Prime 6 = 17 :=
  primeStep_sound rank6 (by decide +kernel)
private theorem rank8 : Nat.nth Nat.Prime 7 = 19 :=
  primeStep_sound rank7 (by decide +kernel)
private theorem rank9 : Nat.nth Nat.Prime 8 = 23 :=
  primeStep_sound rank8 (by decide +kernel)
private theorem rank10 : Nat.nth Nat.Prime 9 = 29 :=
  primeStep_sound rank9 (by decide +kernel)
private theorem rank11 : Nat.nth Nat.Prime 10 = 31 :=
  primeStep_sound rank10 (by decide +kernel)
private theorem rank12 : Nat.nth Nat.Prime 11 = 37 :=
  primeStep_sound rank11 (by decide +kernel)
private theorem rank13 : Nat.nth Nat.Prime 12 = 41 :=
  primeStep_sound rank12 (by decide +kernel)
private theorem rank14 : Nat.nth Nat.Prime 13 = 43 :=
  primeStep_sound rank13 (by decide +kernel)
private theorem rank15 : Nat.nth Nat.Prime 14 = 47 :=
  primeStep_sound rank14 (by decide +kernel)
private theorem rank16 : Nat.nth Nat.Prime 15 = 53 :=
  primeStep_sound rank15 (by decide +kernel)
private theorem rank17 : Nat.nth Nat.Prime 16 = 59 :=
  primeStep_sound rank16 (by decide +kernel)
private theorem rank18 : Nat.nth Nat.Prime 17 = 61 :=
  primeStep_sound rank17 (by decide +kernel)
private theorem rank19 : Nat.nth Nat.Prime 18 = 67 :=
  primeStep_sound rank18 (by decide +kernel)
private theorem rank20 : Nat.nth Nat.Prime 19 = 71 :=
  primeStep_sound rank19 (by decide +kernel)
private theorem rank21 : Nat.nth Nat.Prime 20 = 73 :=
  primeStep_sound rank20 (by decide +kernel)
private theorem rank22 : Nat.nth Nat.Prime 21 = 79 :=
  primeStep_sound rank21 (by decide +kernel)
private theorem rank23 : Nat.nth Nat.Prime 22 = 83 :=
  primeStep_sound rank22 (by decide +kernel)
private theorem rank24 : Nat.nth Nat.Prime 23 = 89 :=
  primeStep_sound rank23 (by decide +kernel)
private theorem rank25 : Nat.nth Nat.Prime 24 = 97 :=
  primeStep_sound rank24 (by decide +kernel)
private theorem rank26 : Nat.nth Nat.Prime 25 = 101 :=
  primeStep_sound rank25 (by decide +kernel)
private theorem rank27 : Nat.nth Nat.Prime 26 = 103 :=
  primeStep_sound rank26 (by decide +kernel)
private theorem rank28 : Nat.nth Nat.Prime 27 = 107 :=
  primeStep_sound rank27 (by decide +kernel)
private theorem rank29 : Nat.nth Nat.Prime 28 = 109 :=
  primeStep_sound rank28 (by decide +kernel)
private theorem rank30 : Nat.nth Nat.Prime 29 = 113 :=
  primeStep_sound rank29 (by decide +kernel)
private theorem rank31 : Nat.nth Nat.Prime 30 = 127 :=
  primeStep_sound rank30 (by decide +kernel)
private theorem rank32 : Nat.nth Nat.Prime 31 = 131 :=
  primeStep_sound rank31 (by decide +kernel)
private theorem rank33 : Nat.nth Nat.Prime 32 = 137 :=
  primeStep_sound rank32 (by decide +kernel)
private theorem rank34 : Nat.nth Nat.Prime 33 = 139 :=
  primeStep_sound rank33 (by decide +kernel)
private theorem rank35 : Nat.nth Nat.Prime 34 = 149 :=
  primeStep_sound rank34 (by decide +kernel)
private theorem rank36 : Nat.nth Nat.Prime 35 = 151 :=
  primeStep_sound rank35 (by decide +kernel)
private theorem rank37 : Nat.nth Nat.Prime 36 = 157 :=
  primeStep_sound rank36 (by decide +kernel)
private theorem rank38 : Nat.nth Nat.Prime 37 = 163 :=
  primeStep_sound rank37 (by decide +kernel)
private theorem rank39 : Nat.nth Nat.Prime 38 = 167 :=
  primeStep_sound rank38 (by decide +kernel)
private theorem rank40 : Nat.nth Nat.Prime 39 = 173 :=
  primeStep_sound rank39 (by decide +kernel)
private theorem rank41 : Nat.nth Nat.Prime 40 = 179 :=
  primeStep_sound rank40 (by decide +kernel)
private theorem rank42 : Nat.nth Nat.Prime 41 = 181 :=
  primeStep_sound rank41 (by decide +kernel)
private theorem rank43 : Nat.nth Nat.Prime 42 = 191 :=
  primeStep_sound rank42 (by decide +kernel)
private theorem rank44 : Nat.nth Nat.Prime 43 = 193 :=
  primeStep_sound rank43 (by decide +kernel)
private theorem rank45 : Nat.nth Nat.Prime 44 = 197 :=
  primeStep_sound rank44 (by decide +kernel)
private theorem rank46 : Nat.nth Nat.Prime 45 = 199 :=
  primeStep_sound rank45 (by decide +kernel)
private theorem rank47 : Nat.nth Nat.Prime 46 = 211 :=
  primeStep_sound rank46 (by decide +kernel)
private theorem rank48 : Nat.nth Nat.Prime 47 = 223 :=
  primeStep_sound rank47 (by decide +kernel)
private theorem rank49 : Nat.nth Nat.Prime 48 = 227 :=
  primeStep_sound rank48 (by decide +kernel)
private theorem rank50 : Nat.nth Nat.Prime 49 = 229 :=
  primeStep_sound rank49 (by decide +kernel)
private theorem rank51 : Nat.nth Nat.Prime 50 = 233 :=
  primeStep_sound rank50 (by decide +kernel)
private theorem rank52 : Nat.nth Nat.Prime 51 = 239 :=
  primeStep_sound rank51 (by decide +kernel)
private theorem rank53 : Nat.nth Nat.Prime 52 = 241 :=
  primeStep_sound rank52 (by decide +kernel)
private theorem rank54 : Nat.nth Nat.Prime 53 = 251 :=
  primeStep_sound rank53 (by decide +kernel)
private theorem rank55 : Nat.nth Nat.Prime 54 = 257 :=
  primeStep_sound rank54 (by decide +kernel)
private theorem rank56 : Nat.nth Nat.Prime 55 = 263 :=
  primeStep_sound rank55 (by decide +kernel)
private theorem rank57 : Nat.nth Nat.Prime 56 = 269 :=
  primeStep_sound rank56 (by decide +kernel)
private theorem rank58 : Nat.nth Nat.Prime 57 = 271 :=
  primeStep_sound rank57 (by decide +kernel)
private theorem rank59 : Nat.nth Nat.Prime 58 = 277 :=
  primeStep_sound rank58 (by decide +kernel)
private theorem rank60 : Nat.nth Nat.Prime 59 = 281 :=
  primeStep_sound rank59 (by decide +kernel)
private theorem rank61 : Nat.nth Nat.Prime 60 = 283 :=
  primeStep_sound rank60 (by decide +kernel)
private theorem rank62 : Nat.nth Nat.Prime 61 = 293 :=
  primeStep_sound rank61 (by decide +kernel)
private theorem rank63 : Nat.nth Nat.Prime 62 = 307 :=
  primeStep_sound rank62 (by decide +kernel)
private theorem rank64 : Nat.nth Nat.Prime 63 = 311 :=
  primeStep_sound rank63 (by decide +kernel)
private theorem rank65 : Nat.nth Nat.Prime 64 = 313 :=
  primeStep_sound rank64 (by decide +kernel)
private theorem rank66 : Nat.nth Nat.Prime 65 = 317 :=
  primeStep_sound rank65 (by decide +kernel)
private theorem rank67 : Nat.nth Nat.Prime 66 = 331 :=
  primeStep_sound rank66 (by decide +kernel)
private theorem rank68 : Nat.nth Nat.Prime 67 = 337 :=
  primeStep_sound rank67 (by decide +kernel)
private theorem rank69 : Nat.nth Nat.Prime 68 = 347 :=
  primeStep_sound rank68 (by decide +kernel)
private theorem rank70 : Nat.nth Nat.Prime 69 = 349 :=
  primeStep_sound rank69 (by decide +kernel)
private theorem rank71 : Nat.nth Nat.Prime 70 = 353 :=
  primeStep_sound rank70 (by decide +kernel)
private theorem rank72 : Nat.nth Nat.Prime 71 = 359 :=
  primeStep_sound rank71 (by decide +kernel)
private theorem rank73 : Nat.nth Nat.Prime 72 = 367 :=
  primeStep_sound rank72 (by decide +kernel)
private theorem rank74 : Nat.nth Nat.Prime 73 = 373 :=
  primeStep_sound rank73 (by decide +kernel)
private theorem rank75 : Nat.nth Nat.Prime 74 = 379 :=
  primeStep_sound rank74 (by decide +kernel)
private theorem rank76 : Nat.nth Nat.Prime 75 = 383 :=
  primeStep_sound rank75 (by decide +kernel)
private theorem rank77 : Nat.nth Nat.Prime 76 = 389 :=
  primeStep_sound rank76 (by decide +kernel)
private theorem rank78 : Nat.nth Nat.Prime 77 = 397 :=
  primeStep_sound rank77 (by decide +kernel)
private theorem rank79 : Nat.nth Nat.Prime 78 = 401 :=
  primeStep_sound rank78 (by decide +kernel)
private theorem rank80 : Nat.nth Nat.Prime 79 = 409 :=
  primeStep_sound rank79 (by decide +kernel)
private theorem rank81 : Nat.nth Nat.Prime 80 = 419 :=
  primeStep_sound rank80 (by decide +kernel)
private theorem rank82 : Nat.nth Nat.Prime 81 = 421 :=
  primeStep_sound rank81 (by decide +kernel)
private theorem rank83 : Nat.nth Nat.Prime 82 = 431 :=
  primeStep_sound rank82 (by decide +kernel)
private theorem rank84 : Nat.nth Nat.Prime 83 = 433 :=
  primeStep_sound rank83 (by decide +kernel)
private theorem rank85 : Nat.nth Nat.Prime 84 = 439 :=
  primeStep_sound rank84 (by decide +kernel)
private theorem rank86 : Nat.nth Nat.Prime 85 = 443 :=
  primeStep_sound rank85 (by decide +kernel)
private theorem rank87 : Nat.nth Nat.Prime 86 = 449 :=
  primeStep_sound rank86 (by decide +kernel)
private theorem rank88 : Nat.nth Nat.Prime 87 = 457 :=
  primeStep_sound rank87 (by decide +kernel)
private theorem rank89 : Nat.nth Nat.Prime 88 = 461 :=
  primeStep_sound rank88 (by decide +kernel)
private theorem rank90 : Nat.nth Nat.Prime 89 = 463 :=
  primeStep_sound rank89 (by decide +kernel)
private theorem rank91 : Nat.nth Nat.Prime 90 = 467 :=
  primeStep_sound rank90 (by decide +kernel)
private theorem rank92 : Nat.nth Nat.Prime 91 = 479 :=
  primeStep_sound rank91 (by decide +kernel)
private theorem rank93 : Nat.nth Nat.Prime 92 = 487 :=
  primeStep_sound rank92 (by decide +kernel)
private theorem rank94 : Nat.nth Nat.Prime 93 = 491 :=
  primeStep_sound rank93 (by decide +kernel)
private theorem rank95 : Nat.nth Nat.Prime 94 = 499 :=
  primeStep_sound rank94 (by decide +kernel)
private theorem rank96 : Nat.nth Nat.Prime 95 = 503 :=
  primeStep_sound rank95 (by decide +kernel)
private theorem rank97 : Nat.nth Nat.Prime 96 = 509 :=
  primeStep_sound rank96 (by decide +kernel)
private theorem rank98 : Nat.nth Nat.Prime 97 = 521 :=
  primeStep_sound rank97 (by decide +kernel)
private theorem rank99 : Nat.nth Nat.Prime 98 = 523 :=
  primeStep_sound rank98 (by decide +kernel)
private theorem rank100 : Nat.nth Nat.Prime 99 = 541 :=
  primeStep_sound rank99 (by decide +kernel)
private theorem rank101 : Nat.nth Nat.Prime 100 = 547 :=
  primeStep_sound rank100 (by decide +kernel)
private theorem rank102 : Nat.nth Nat.Prime 101 = 557 :=
  primeStep_sound rank101 (by decide +kernel)
private theorem rank103 : Nat.nth Nat.Prime 102 = 563 :=
  primeStep_sound rank102 (by decide +kernel)
private theorem rank104 : Nat.nth Nat.Prime 103 = 569 :=
  primeStep_sound rank103 (by decide +kernel)
private theorem rank105 : Nat.nth Nat.Prime 104 = 571 :=
  primeStep_sound rank104 (by decide +kernel)
private theorem rank106 : Nat.nth Nat.Prime 105 = 577 :=
  primeStep_sound rank105 (by decide +kernel)
private theorem rank107 : Nat.nth Nat.Prime 106 = 587 :=
  primeStep_sound rank106 (by decide +kernel)
private theorem rank108 : Nat.nth Nat.Prime 107 = 593 :=
  primeStep_sound rank107 (by decide +kernel)
private theorem rank109 : Nat.nth Nat.Prime 108 = 599 :=
  primeStep_sound rank108 (by decide +kernel)
private theorem rank110 : Nat.nth Nat.Prime 109 = 601 :=
  primeStep_sound rank109 (by decide +kernel)
private theorem rank111 : Nat.nth Nat.Prime 110 = 607 :=
  primeStep_sound rank110 (by decide +kernel)
private theorem rank112 : Nat.nth Nat.Prime 111 = 613 :=
  primeStep_sound rank111 (by decide +kernel)
private theorem rank113 : Nat.nth Nat.Prime 112 = 617 :=
  primeStep_sound rank112 (by decide +kernel)
private theorem rank114 : Nat.nth Nat.Prime 113 = 619 :=
  primeStep_sound rank113 (by decide +kernel)
private theorem rank115 : Nat.nth Nat.Prime 114 = 631 :=
  primeStep_sound rank114 (by decide +kernel)
private theorem rank116 : Nat.nth Nat.Prime 115 = 641 :=
  primeStep_sound rank115 (by decide +kernel)
private theorem rank117 : Nat.nth Nat.Prime 116 = 643 :=
  primeStep_sound rank116 (by decide +kernel)
private theorem rank118 : Nat.nth Nat.Prime 117 = 647 :=
  primeStep_sound rank117 (by decide +kernel)
private theorem rank119 : Nat.nth Nat.Prime 118 = 653 :=
  primeStep_sound rank118 (by decide +kernel)
private theorem rank120 : Nat.nth Nat.Prime 119 = 659 :=
  primeStep_sound rank119 (by decide +kernel)
private theorem rank121 : Nat.nth Nat.Prime 120 = 661 :=
  primeStep_sound rank120 (by decide +kernel)
private theorem rank122 : Nat.nth Nat.Prime 121 = 673 :=
  primeStep_sound rank121 (by decide +kernel)
private theorem rank123 : Nat.nth Nat.Prime 122 = 677 :=
  primeStep_sound rank122 (by decide +kernel)
private theorem rank124 : Nat.nth Nat.Prime 123 = 683 :=
  primeStep_sound rank123 (by decide +kernel)
private theorem rank125 : Nat.nth Nat.Prime 124 = 691 :=
  primeStep_sound rank124 (by decide +kernel)
private theorem rank126 : Nat.nth Nat.Prime 125 = 701 :=
  primeStep_sound rank125 (by decide +kernel)
private theorem rank127 : Nat.nth Nat.Prime 126 = 709 :=
  primeStep_sound rank126 (by decide +kernel)
private theorem rank128 : Nat.nth Nat.Prime 127 = 719 :=
  primeStep_sound rank127 (by decide +kernel)
private theorem rank129 : Nat.nth Nat.Prime 128 = 727 :=
  primeStep_sound rank128 (by decide +kernel)
private theorem rank130 : Nat.nth Nat.Prime 129 = 733 :=
  primeStep_sound rank129 (by decide +kernel)
private theorem rank131 : Nat.nth Nat.Prime 130 = 739 :=
  primeStep_sound rank130 (by decide +kernel)
private theorem rank132 : Nat.nth Nat.Prime 131 = 743 :=
  primeStep_sound rank131 (by decide +kernel)
private theorem rank133 : Nat.nth Nat.Prime 132 = 751 :=
  primeStep_sound rank132 (by decide +kernel)
private theorem rank134 : Nat.nth Nat.Prime 133 = 757 :=
  primeStep_sound rank133 (by decide +kernel)
private theorem rank135 : Nat.nth Nat.Prime 134 = 761 :=
  primeStep_sound rank134 (by decide +kernel)
private theorem rank136 : Nat.nth Nat.Prime 135 = 769 :=
  primeStep_sound rank135 (by decide +kernel)
private theorem rank137 : Nat.nth Nat.Prime 136 = 773 :=
  primeStep_sound rank136 (by decide +kernel)
private theorem rank138 : Nat.nth Nat.Prime 137 = 787 :=
  primeStep_sound rank137 (by decide +kernel)
private theorem rank139 : Nat.nth Nat.Prime 138 = 797 :=
  primeStep_sound rank138 (by decide +kernel)
private theorem rank140 : Nat.nth Nat.Prime 139 = 809 :=
  primeStep_sound rank139 (by decide +kernel)
private theorem rank141 : Nat.nth Nat.Prime 140 = 811 :=
  primeStep_sound rank140 (by decide +kernel)
private theorem rank142 : Nat.nth Nat.Prime 141 = 821 :=
  primeStep_sound rank141 (by decide +kernel)
private theorem rank143 : Nat.nth Nat.Prime 142 = 823 :=
  primeStep_sound rank142 (by decide +kernel)
private theorem rank144 : Nat.nth Nat.Prime 143 = 827 :=
  primeStep_sound rank143 (by decide +kernel)
private theorem rank145 : Nat.nth Nat.Prime 144 = 829 :=
  primeStep_sound rank144 (by decide +kernel)
private theorem rank146 : Nat.nth Nat.Prime 145 = 839 :=
  primeStep_sound rank145 (by decide +kernel)
private theorem rank147 : Nat.nth Nat.Prime 146 = 853 :=
  primeStep_sound rank146 (by decide +kernel)
private theorem rank148 : Nat.nth Nat.Prime 147 = 857 :=
  primeStep_sound rank147 (by decide +kernel)
private theorem rank149 : Nat.nth Nat.Prime 148 = 859 :=
  primeStep_sound rank148 (by decide +kernel)
private theorem rank150 : Nat.nth Nat.Prime 149 = 863 :=
  primeStep_sound rank149 (by decide +kernel)
private theorem rank151 : Nat.nth Nat.Prime 150 = 877 :=
  primeStep_sound rank150 (by decide +kernel)
private theorem rank152 : Nat.nth Nat.Prime 151 = 881 :=
  primeStep_sound rank151 (by decide +kernel)
private theorem rank153 : Nat.nth Nat.Prime 152 = 883 :=
  primeStep_sound rank152 (by decide +kernel)
private theorem rank154 : Nat.nth Nat.Prime 153 = 887 :=
  primeStep_sound rank153 (by decide +kernel)
private theorem rank155 : Nat.nth Nat.Prime 154 = 907 :=
  primeStep_sound rank154 (by decide +kernel)
private theorem rank156 : Nat.nth Nat.Prime 155 = 911 :=
  primeStep_sound rank155 (by decide +kernel)
private theorem rank157 : Nat.nth Nat.Prime 156 = 919 :=
  primeStep_sound rank156 (by decide +kernel)
private theorem rank158 : Nat.nth Nat.Prime 157 = 929 :=
  primeStep_sound rank157 (by decide +kernel)
private theorem rank159 : Nat.nth Nat.Prime 158 = 937 :=
  primeStep_sound rank158 (by decide +kernel)
private theorem rank160 : Nat.nth Nat.Prime 159 = 941 :=
  primeStep_sound rank159 (by decide +kernel)
private theorem rank161 : Nat.nth Nat.Prime 160 = 947 :=
  primeStep_sound rank160 (by decide +kernel)
private theorem rank162 : Nat.nth Nat.Prime 161 = 953 :=
  primeStep_sound rank161 (by decide +kernel)
private theorem rank163 : Nat.nth Nat.Prime 162 = 967 :=
  primeStep_sound rank162 (by decide +kernel)
private theorem rank164 : Nat.nth Nat.Prime 163 = 971 :=
  primeStep_sound rank163 (by decide +kernel)
private theorem rank165 : Nat.nth Nat.Prime 164 = 977 :=
  primeStep_sound rank164 (by decide +kernel)
private theorem rank166 : Nat.nth Nat.Prime 165 = 983 :=
  primeStep_sound rank165 (by decide +kernel)
private theorem rank167 : Nat.nth Nat.Prime 166 = 991 :=
  primeStep_sound rank166 (by decide +kernel)
private theorem rank168 : Nat.nth Nat.Prime 167 = 997 :=
  primeStep_sound rank167 (by decide +kernel)
private theorem rank169 : Nat.nth Nat.Prime 168 = 1009 :=
  primeStep_sound rank168 (by decide +kernel)
private theorem rank170 : Nat.nth Nat.Prime 169 = 1013 :=
  primeStep_sound rank169 (by decide +kernel)
private theorem rank171 : Nat.nth Nat.Prime 170 = 1019 :=
  primeStep_sound rank170 (by decide +kernel)
private theorem rank172 : Nat.nth Nat.Prime 171 = 1021 :=
  primeStep_sound rank171 (by decide +kernel)
private theorem rank173 : Nat.nth Nat.Prime 172 = 1031 :=
  primeStep_sound rank172 (by decide +kernel)
private theorem rank174 : Nat.nth Nat.Prime 173 = 1033 :=
  primeStep_sound rank173 (by decide +kernel)
private theorem rank175 : Nat.nth Nat.Prime 174 = 1039 :=
  primeStep_sound rank174 (by decide +kernel)
private theorem rank176 : Nat.nth Nat.Prime 175 = 1049 :=
  primeStep_sound rank175 (by decide +kernel)
private theorem rank177 : Nat.nth Nat.Prime 176 = 1051 :=
  primeStep_sound rank176 (by decide +kernel)
private theorem rank178 : Nat.nth Nat.Prime 177 = 1061 :=
  primeStep_sound rank177 (by decide +kernel)
private theorem rank179 : Nat.nth Nat.Prime 178 = 1063 :=
  primeStep_sound rank178 (by decide +kernel)
private theorem rank180 : Nat.nth Nat.Prime 179 = 1069 :=
  primeStep_sound rank179 (by decide +kernel)
private theorem rank181 : Nat.nth Nat.Prime 180 = 1087 :=
  primeStep_sound rank180 (by decide +kernel)
private theorem rank182 : Nat.nth Nat.Prime 181 = 1091 :=
  primeStep_sound rank181 (by decide +kernel)
private theorem rank183 : Nat.nth Nat.Prime 182 = 1093 :=
  primeStep_sound rank182 (by decide +kernel)
private theorem rank184 : Nat.nth Nat.Prime 183 = 1097 :=
  primeStep_sound rank183 (by decide +kernel)
private theorem rank185 : Nat.nth Nat.Prime 184 = 1103 :=
  primeStep_sound rank184 (by decide +kernel)
private theorem rank186 : Nat.nth Nat.Prime 185 = 1109 :=
  primeStep_sound rank185 (by decide +kernel)
private theorem rank187 : Nat.nth Nat.Prime 186 = 1117 :=
  primeStep_sound rank186 (by decide +kernel)
private theorem rank188 : Nat.nth Nat.Prime 187 = 1123 :=
  primeStep_sound rank187 (by decide +kernel)
private theorem rank189 : Nat.nth Nat.Prime 188 = 1129 :=
  primeStep_sound rank188 (by decide +kernel)
private theorem rank190 : Nat.nth Nat.Prime 189 = 1151 :=
  primeStep_sound rank189 (by decide +kernel)
private theorem rank191 : Nat.nth Nat.Prime 190 = 1153 :=
  primeStep_sound rank190 (by decide +kernel)
private theorem rank192 : Nat.nth Nat.Prime 191 = 1163 :=
  primeStep_sound rank191 (by decide +kernel)
private theorem rank193 : Nat.nth Nat.Prime 192 = 1171 :=
  primeStep_sound rank192 (by decide +kernel)
private theorem rank194 : Nat.nth Nat.Prime 193 = 1181 :=
  primeStep_sound rank193 (by decide +kernel)
private theorem rank195 : Nat.nth Nat.Prime 194 = 1187 :=
  primeStep_sound rank194 (by decide +kernel)
private theorem rank196 : Nat.nth Nat.Prime 195 = 1193 :=
  primeStep_sound rank195 (by decide +kernel)
private theorem rank197 : Nat.nth Nat.Prime 196 = 1201 :=
  primeStep_sound rank196 (by decide +kernel)
private theorem rank198 : Nat.nth Nat.Prime 197 = 1213 :=
  primeStep_sound rank197 (by decide +kernel)
private theorem rank199 : Nat.nth Nat.Prime 198 = 1217 :=
  primeStep_sound rank198 (by decide +kernel)
private theorem rank200 : Nat.nth Nat.Prime 199 = 1223 :=
  primeStep_sound rank199 (by decide +kernel)
private theorem rank201 : Nat.nth Nat.Prime 200 = 1229 :=
  primeStep_sound rank200 (by decide +kernel)
private theorem rank202 : Nat.nth Nat.Prime 201 = 1231 :=
  primeStep_sound rank201 (by decide +kernel)
private theorem rank203 : Nat.nth Nat.Prime 202 = 1237 :=
  primeStep_sound rank202 (by decide +kernel)
private theorem rank204 : Nat.nth Nat.Prime 203 = 1249 :=
  primeStep_sound rank203 (by decide +kernel)
private theorem rank205 : Nat.nth Nat.Prime 204 = 1259 :=
  primeStep_sound rank204 (by decide +kernel)
private theorem rank206 : Nat.nth Nat.Prime 205 = 1277 :=
  primeStep_sound rank205 (by decide +kernel)
private theorem rank207 : Nat.nth Nat.Prime 206 = 1279 :=
  primeStep_sound rank206 (by decide +kernel)
private theorem rank208 : Nat.nth Nat.Prime 207 = 1283 :=
  primeStep_sound rank207 (by decide +kernel)
private theorem rank209 : Nat.nth Nat.Prime 208 = 1289 :=
  primeStep_sound rank208 (by decide +kernel)
private theorem rank210 : Nat.nth Nat.Prime 209 = 1291 :=
  primeStep_sound rank209 (by decide +kernel)
private theorem rank211 : Nat.nth Nat.Prime 210 = 1297 :=
  primeStep_sound rank210 (by decide +kernel)
private theorem rank212 : Nat.nth Nat.Prime 211 = 1301 :=
  primeStep_sound rank211 (by decide +kernel)
private theorem rank213 : Nat.nth Nat.Prime 212 = 1303 :=
  primeStep_sound rank212 (by decide +kernel)
private theorem rank214 : Nat.nth Nat.Prime 213 = 1307 :=
  primeStep_sound rank213 (by decide +kernel)
private theorem rank215 : Nat.nth Nat.Prime 214 = 1319 :=
  primeStep_sound rank214 (by decide +kernel)
private theorem rank216 : Nat.nth Nat.Prime 215 = 1321 :=
  primeStep_sound rank215 (by decide +kernel)
private theorem rank217 : Nat.nth Nat.Prime 216 = 1327 :=
  primeStep_sound rank216 (by decide +kernel)
private theorem rank218 : Nat.nth Nat.Prime 217 = 1361 :=
  primeStep_sound rank217 (by decide +kernel)
private theorem rank219 : Nat.nth Nat.Prime 218 = 1367 :=
  primeStep_sound rank218 (by decide +kernel)
private theorem rank220 : Nat.nth Nat.Prime 219 = 1373 :=
  primeStep_sound rank219 (by decide +kernel)
private theorem rank221 : Nat.nth Nat.Prime 220 = 1381 :=
  primeStep_sound rank220 (by decide +kernel)
private theorem rank222 : Nat.nth Nat.Prime 221 = 1399 :=
  primeStep_sound rank221 (by decide +kernel)
private theorem rank223 : Nat.nth Nat.Prime 222 = 1409 :=
  primeStep_sound rank222 (by decide +kernel)
private theorem rank224 : Nat.nth Nat.Prime 223 = 1423 :=
  primeStep_sound rank223 (by decide +kernel)
private theorem rank225 : Nat.nth Nat.Prime 224 = 1427 :=
  primeStep_sound rank224 (by decide +kernel)
private theorem rank226 : Nat.nth Nat.Prime 225 = 1429 :=
  primeStep_sound rank225 (by decide +kernel)
private theorem rank227 : Nat.nth Nat.Prime 226 = 1433 :=
  primeStep_sound rank226 (by decide +kernel)
private theorem rank228 : Nat.nth Nat.Prime 227 = 1439 :=
  primeStep_sound rank227 (by decide +kernel)
private theorem rank229 : Nat.nth Nat.Prime 228 = 1447 :=
  primeStep_sound rank228 (by decide +kernel)
private theorem rank230 : Nat.nth Nat.Prime 229 = 1451 :=
  primeStep_sound rank229 (by decide +kernel)
private theorem rank231 : Nat.nth Nat.Prime 230 = 1453 :=
  primeStep_sound rank230 (by decide +kernel)
private theorem rank232 : Nat.nth Nat.Prime 231 = 1459 :=
  primeStep_sound rank231 (by decide +kernel)
private theorem rank233 : Nat.nth Nat.Prime 232 = 1471 :=
  primeStep_sound rank232 (by decide +kernel)
private theorem rank234 : Nat.nth Nat.Prime 233 = 1481 :=
  primeStep_sound rank233 (by decide +kernel)
private theorem rank235 : Nat.nth Nat.Prime 234 = 1483 :=
  primeStep_sound rank234 (by decide +kernel)
private theorem rank236 : Nat.nth Nat.Prime 235 = 1487 :=
  primeStep_sound rank235 (by decide +kernel)
private theorem rank237 : Nat.nth Nat.Prime 236 = 1489 :=
  primeStep_sound rank236 (by decide +kernel)
private theorem rank238 : Nat.nth Nat.Prime 237 = 1493 :=
  primeStep_sound rank237 (by decide +kernel)
private theorem rank239 : Nat.nth Nat.Prime 238 = 1499 :=
  primeStep_sound rank238 (by decide +kernel)
private theorem rank240 : Nat.nth Nat.Prime 239 = 1511 :=
  primeStep_sound rank239 (by decide +kernel)
private theorem rank241 : Nat.nth Nat.Prime 240 = 1523 :=
  primeStep_sound rank240 (by decide +kernel)
private theorem rank242 : Nat.nth Nat.Prime 241 = 1531 :=
  primeStep_sound rank241 (by decide +kernel)
private theorem rank243 : Nat.nth Nat.Prime 242 = 1543 :=
  primeStep_sound rank242 (by decide +kernel)
private theorem rank244 : Nat.nth Nat.Prime 243 = 1549 :=
  primeStep_sound rank243 (by decide +kernel)
private theorem rank245 : Nat.nth Nat.Prime 244 = 1553 :=
  primeStep_sound rank244 (by decide +kernel)
private theorem rank246 : Nat.nth Nat.Prime 245 = 1559 :=
  primeStep_sound rank245 (by decide +kernel)
private theorem rank247 : Nat.nth Nat.Prime 246 = 1567 :=
  primeStep_sound rank246 (by decide +kernel)
private theorem rank248 : Nat.nth Nat.Prime 247 = 1571 :=
  primeStep_sound rank247 (by decide +kernel)
private theorem rank249 : Nat.nth Nat.Prime 248 = 1579 :=
  primeStep_sound rank248 (by decide +kernel)
private theorem rank250 : Nat.nth Nat.Prime 249 = 1583 :=
  primeStep_sound rank249 (by decide +kernel)
private theorem rank251 : Nat.nth Nat.Prime 250 = 1597 :=
  primeStep_sound rank250 (by decide +kernel)
private theorem rank252 : Nat.nth Nat.Prime 251 = 1601 :=
  primeStep_sound rank251 (by decide +kernel)
private theorem rank253 : Nat.nth Nat.Prime 252 = 1607 :=
  primeStep_sound rank252 (by decide +kernel)
private theorem rank254 : Nat.nth Nat.Prime 253 = 1609 :=
  primeStep_sound rank253 (by decide +kernel)
private theorem rank255 : Nat.nth Nat.Prime 254 = 1613 :=
  primeStep_sound rank254 (by decide +kernel)
private theorem rank256 : Nat.nth Nat.Prime 255 = 1619 :=
  primeStep_sound rank255 (by decide +kernel)
private theorem rank257 : Nat.nth Nat.Prime 256 = 1621 :=
  primeStep_sound rank256 (by decide +kernel)
private theorem rank258 : Nat.nth Nat.Prime 257 = 1627 :=
  primeStep_sound rank257 (by decide +kernel)
private theorem rank259 : Nat.nth Nat.Prime 258 = 1637 :=
  primeStep_sound rank258 (by decide +kernel)
private theorem rank260 : Nat.nth Nat.Prime 259 = 1657 :=
  primeStep_sound rank259 (by decide +kernel)
private theorem rank261 : Nat.nth Nat.Prime 260 = 1663 :=
  primeStep_sound rank260 (by decide +kernel)
private theorem rank262 : Nat.nth Nat.Prime 261 = 1667 :=
  primeStep_sound rank261 (by decide +kernel)
private theorem rank263 : Nat.nth Nat.Prime 262 = 1669 :=
  primeStep_sound rank262 (by decide +kernel)
private theorem rank264 : Nat.nth Nat.Prime 263 = 1693 :=
  primeStep_sound rank263 (by decide +kernel)
private theorem rank265 : Nat.nth Nat.Prime 264 = 1697 :=
  primeStep_sound rank264 (by decide +kernel)
private theorem rank266 : Nat.nth Nat.Prime 265 = 1699 :=
  primeStep_sound rank265 (by decide +kernel)
private theorem rank267 : Nat.nth Nat.Prime 266 = 1709 :=
  primeStep_sound rank266 (by decide +kernel)
private theorem rank268 : Nat.nth Nat.Prime 267 = 1721 :=
  primeStep_sound rank267 (by decide +kernel)
private theorem rank269 : Nat.nth Nat.Prime 268 = 1723 :=
  primeStep_sound rank268 (by decide +kernel)
private theorem rank270 : Nat.nth Nat.Prime 269 = 1733 :=
  primeStep_sound rank269 (by decide +kernel)
private theorem rank271 : Nat.nth Nat.Prime 270 = 1741 :=
  primeStep_sound rank270 (by decide +kernel)
private theorem rank272 : Nat.nth Nat.Prime 271 = 1747 :=
  primeStep_sound rank271 (by decide +kernel)
private theorem rank273 : Nat.nth Nat.Prime 272 = 1753 :=
  primeStep_sound rank272 (by decide +kernel)
private theorem rank274 : Nat.nth Nat.Prime 273 = 1759 :=
  primeStep_sound rank273 (by decide +kernel)
private theorem rank275 : Nat.nth Nat.Prime 274 = 1777 :=
  primeStep_sound rank274 (by decide +kernel)
private theorem rank276 : Nat.nth Nat.Prime 275 = 1783 :=
  primeStep_sound rank275 (by decide +kernel)
private theorem rank277 : Nat.nth Nat.Prime 276 = 1787 :=
  primeStep_sound rank276 (by decide +kernel)
private theorem rank278 : Nat.nth Nat.Prime 277 = 1789 :=
  primeStep_sound rank277 (by decide +kernel)
private theorem rank279 : Nat.nth Nat.Prime 278 = 1801 :=
  primeStep_sound rank278 (by decide +kernel)
private theorem rank280 : Nat.nth Nat.Prime 279 = 1811 :=
  primeStep_sound rank279 (by decide +kernel)
private theorem rank281 : Nat.nth Nat.Prime 280 = 1823 :=
  primeStep_sound rank280 (by decide +kernel)
private theorem rank282 : Nat.nth Nat.Prime 281 = 1831 :=
  primeStep_sound rank281 (by decide +kernel)
private theorem rank283 : Nat.nth Nat.Prime 282 = 1847 :=
  primeStep_sound rank282 (by decide +kernel)
private theorem rank284 : Nat.nth Nat.Prime 283 = 1861 :=
  primeStep_sound rank283 (by decide +kernel)
private theorem rank285 : Nat.nth Nat.Prime 284 = 1867 :=
  primeStep_sound rank284 (by decide +kernel)
private theorem rank286 : Nat.nth Nat.Prime 285 = 1871 :=
  primeStep_sound rank285 (by decide +kernel)
private theorem rank287 : Nat.nth Nat.Prime 286 = 1873 :=
  primeStep_sound rank286 (by decide +kernel)
private theorem rank288 : Nat.nth Nat.Prime 287 = 1877 :=
  primeStep_sound rank287 (by decide +kernel)
private theorem rank289 : Nat.nth Nat.Prime 288 = 1879 :=
  primeStep_sound rank288 (by decide +kernel)
private theorem rank290 : Nat.nth Nat.Prime 289 = 1889 :=
  primeStep_sound rank289 (by decide +kernel)
private theorem rank291 : Nat.nth Nat.Prime 290 = 1901 :=
  primeStep_sound rank290 (by decide +kernel)
private theorem rank292 : Nat.nth Nat.Prime 291 = 1907 :=
  primeStep_sound rank291 (by decide +kernel)
private theorem rank293 : Nat.nth Nat.Prime 292 = 1913 :=
  primeStep_sound rank292 (by decide +kernel)
private theorem rank294 : Nat.nth Nat.Prime 293 = 1931 :=
  primeStep_sound rank293 (by decide +kernel)
private theorem rank295 : Nat.nth Nat.Prime 294 = 1933 :=
  primeStep_sound rank294 (by decide +kernel)
private theorem rank296 : Nat.nth Nat.Prime 295 = 1949 :=
  primeStep_sound rank295 (by decide +kernel)
private theorem rank297 : Nat.nth Nat.Prime 296 = 1951 :=
  primeStep_sound rank296 (by decide +kernel)
private theorem rank298 : Nat.nth Nat.Prime 297 = 1973 :=
  primeStep_sound rank297 (by decide +kernel)
private theorem rank299 : Nat.nth Nat.Prime 298 = 1979 :=
  primeStep_sound rank298 (by decide +kernel)
private theorem rank300 : Nat.nth Nat.Prime 299 = 1987 :=
  primeStep_sound rank299 (by decide +kernel)
private theorem rank301 : Nat.nth Nat.Prime 300 = 1993 :=
  primeStep_sound rank300 (by decide +kernel)
private theorem rank302 : Nat.nth Nat.Prime 301 = 1997 :=
  primeStep_sound rank301 (by decide +kernel)
private theorem rank303 : Nat.nth Nat.Prime 302 = 1999 :=
  primeStep_sound rank302 (by decide +kernel)
private theorem rank304 : Nat.nth Nat.Prime 303 = 2003 :=
  primeStep_sound rank303 (by decide +kernel)
private theorem rank305 : Nat.nth Nat.Prime 304 = 2011 :=
  primeStep_sound rank304 (by decide +kernel)
private theorem rank306 : Nat.nth Nat.Prime 305 = 2017 :=
  primeStep_sound rank305 (by decide +kernel)
private theorem rank307 : Nat.nth Nat.Prime 306 = 2027 :=
  primeStep_sound rank306 (by decide +kernel)
private theorem rank308 : Nat.nth Nat.Prime 307 = 2029 :=
  primeStep_sound rank307 (by decide +kernel)
private theorem rank309 : Nat.nth Nat.Prime 308 = 2039 :=
  primeStep_sound rank308 (by decide +kernel)
private theorem rank310 : Nat.nth Nat.Prime 309 = 2053 :=
  primeStep_sound rank309 (by decide +kernel)
private theorem rank311 : Nat.nth Nat.Prime 310 = 2063 :=
  primeStep_sound rank310 (by decide +kernel)
private theorem rank312 : Nat.nth Nat.Prime 311 = 2069 :=
  primeStep_sound rank311 (by decide +kernel)
private theorem rank313 : Nat.nth Nat.Prime 312 = 2081 :=
  primeStep_sound rank312 (by decide +kernel)
private theorem rank314 : Nat.nth Nat.Prime 313 = 2083 :=
  primeStep_sound rank313 (by decide +kernel)
private theorem rank315 : Nat.nth Nat.Prime 314 = 2087 :=
  primeStep_sound rank314 (by decide +kernel)
private theorem rank316 : Nat.nth Nat.Prime 315 = 2089 :=
  primeStep_sound rank315 (by decide +kernel)
private theorem rank317 : Nat.nth Nat.Prime 316 = 2099 :=
  primeStep_sound rank316 (by decide +kernel)
private theorem rank318 : Nat.nth Nat.Prime 317 = 2111 :=
  primeStep_sound rank317 (by decide +kernel)
private theorem rank319 : Nat.nth Nat.Prime 318 = 2113 :=
  primeStep_sound rank318 (by decide +kernel)
private theorem rank320 : Nat.nth Nat.Prime 319 = 2129 :=
  primeStep_sound rank319 (by decide +kernel)
private theorem rank321 : Nat.nth Nat.Prime 320 = 2131 :=
  primeStep_sound rank320 (by decide +kernel)
private theorem rank322 : Nat.nth Nat.Prime 321 = 2137 :=
  primeStep_sound rank321 (by decide +kernel)
private theorem rank323 : Nat.nth Nat.Prime 322 = 2141 :=
  primeStep_sound rank322 (by decide +kernel)
private theorem rank324 : Nat.nth Nat.Prime 323 = 2143 :=
  primeStep_sound rank323 (by decide +kernel)
private theorem rank325 : Nat.nth Nat.Prime 324 = 2153 :=
  primeStep_sound rank324 (by decide +kernel)
private theorem rank326 : Nat.nth Nat.Prime 325 = 2161 :=
  primeStep_sound rank325 (by decide +kernel)
private theorem rank327 : Nat.nth Nat.Prime 326 = 2179 :=
  primeStep_sound rank326 (by decide +kernel)
private theorem rank328 : Nat.nth Nat.Prime 327 = 2203 :=
  primeStep_sound rank327 (by decide +kernel)
private theorem rank329 : Nat.nth Nat.Prime 328 = 2207 :=
  primeStep_sound rank328 (by decide +kernel)
private theorem rank330 : Nat.nth Nat.Prime 329 = 2213 :=
  primeStep_sound rank329 (by decide +kernel)
private theorem rank331 : Nat.nth Nat.Prime 330 = 2221 :=
  primeStep_sound rank330 (by decide +kernel)
private theorem rank332 : Nat.nth Nat.Prime 331 = 2237 :=
  primeStep_sound rank331 (by decide +kernel)
private theorem rank333 : Nat.nth Nat.Prime 332 = 2239 :=
  primeStep_sound rank332 (by decide +kernel)
private theorem rank334 : Nat.nth Nat.Prime 333 = 2243 :=
  primeStep_sound rank333 (by decide +kernel)
private theorem rank335 : Nat.nth Nat.Prime 334 = 2251 :=
  primeStep_sound rank334 (by decide +kernel)
private theorem rank336 : Nat.nth Nat.Prime 335 = 2267 :=
  primeStep_sound rank335 (by decide +kernel)
private theorem rank337 : Nat.nth Nat.Prime 336 = 2269 :=
  primeStep_sound rank336 (by decide +kernel)
private theorem rank338 : Nat.nth Nat.Prime 337 = 2273 :=
  primeStep_sound rank337 (by decide +kernel)
private theorem rank339 : Nat.nth Nat.Prime 338 = 2281 :=
  primeStep_sound rank338 (by decide +kernel)
private theorem rank340 : Nat.nth Nat.Prime 339 = 2287 :=
  primeStep_sound rank339 (by decide +kernel)
private theorem rank341 : Nat.nth Nat.Prime 340 = 2293 :=
  primeStep_sound rank340 (by decide +kernel)
private theorem rank342 : Nat.nth Nat.Prime 341 = 2297 :=
  primeStep_sound rank341 (by decide +kernel)
private theorem rank343 : Nat.nth Nat.Prime 342 = 2309 :=
  primeStep_sound rank342 (by decide +kernel)
private theorem rank344 : Nat.nth Nat.Prime 343 = 2311 :=
  primeStep_sound rank343 (by decide +kernel)
private theorem rank345 : Nat.nth Nat.Prime 344 = 2333 :=
  primeStep_sound rank344 (by decide +kernel)
private theorem rank346 : Nat.nth Nat.Prime 345 = 2339 :=
  primeStep_sound rank345 (by decide +kernel)
private theorem rank347 : Nat.nth Nat.Prime 346 = 2341 :=
  primeStep_sound rank346 (by decide +kernel)
private theorem rank348 : Nat.nth Nat.Prime 347 = 2347 :=
  primeStep_sound rank347 (by decide +kernel)
private theorem rank349 : Nat.nth Nat.Prime 348 = 2351 :=
  primeStep_sound rank348 (by decide +kernel)
private theorem rank350 : Nat.nth Nat.Prime 349 = 2357 :=
  primeStep_sound rank349 (by decide +kernel)
private theorem rank351 : Nat.nth Nat.Prime 350 = 2371 :=
  primeStep_sound rank350 (by decide +kernel)
private theorem rank352 : Nat.nth Nat.Prime 351 = 2377 :=
  primeStep_sound rank351 (by decide +kernel)
private theorem rank353 : Nat.nth Nat.Prime 352 = 2381 :=
  primeStep_sound rank352 (by decide +kernel)
private theorem rank354 : Nat.nth Nat.Prime 353 = 2383 :=
  primeStep_sound rank353 (by decide +kernel)
private theorem rank355 : Nat.nth Nat.Prime 354 = 2389 :=
  primeStep_sound rank354 (by decide +kernel)
private theorem rank356 : Nat.nth Nat.Prime 355 = 2393 :=
  primeStep_sound rank355 (by decide +kernel)
private theorem rank357 : Nat.nth Nat.Prime 356 = 2399 :=
  primeStep_sound rank356 (by decide +kernel)
private theorem rank358 : Nat.nth Nat.Prime 357 = 2411 :=
  primeStep_sound rank357 (by decide +kernel)
private theorem rank359 : Nat.nth Nat.Prime 358 = 2417 :=
  primeStep_sound rank358 (by decide +kernel)
private theorem rank360 : Nat.nth Nat.Prime 359 = 2423 :=
  primeStep_sound rank359 (by decide +kernel)
private theorem rank361 : Nat.nth Nat.Prime 360 = 2437 :=
  primeStep_sound rank360 (by decide +kernel)
private theorem rank362 : Nat.nth Nat.Prime 361 = 2441 :=
  primeStep_sound rank361 (by decide +kernel)
private theorem rank363 : Nat.nth Nat.Prime 362 = 2447 :=
  primeStep_sound rank362 (by decide +kernel)
private theorem rank364 : Nat.nth Nat.Prime 363 = 2459 :=
  primeStep_sound rank363 (by decide +kernel)
private theorem rank365 : Nat.nth Nat.Prime 364 = 2467 :=
  primeStep_sound rank364 (by decide +kernel)
private theorem rank366 : Nat.nth Nat.Prime 365 = 2473 :=
  primeStep_sound rank365 (by decide +kernel)
private theorem rank367 : Nat.nth Nat.Prime 366 = 2477 :=
  primeStep_sound rank366 (by decide +kernel)
private theorem rank368 : Nat.nth Nat.Prime 367 = 2503 :=
  primeStep_sound rank367 (by decide +kernel)
private theorem rank369 : Nat.nth Nat.Prime 368 = 2521 :=
  primeStep_sound rank368 (by decide +kernel)
private theorem rank370 : Nat.nth Nat.Prime 369 = 2531 :=
  primeStep_sound rank369 (by decide +kernel)
private theorem rank371 : Nat.nth Nat.Prime 370 = 2539 :=
  primeStep_sound rank370 (by decide +kernel)
private theorem rank372 : Nat.nth Nat.Prime 371 = 2543 :=
  primeStep_sound rank371 (by decide +kernel)
private theorem rank373 : Nat.nth Nat.Prime 372 = 2549 :=
  primeStep_sound rank372 (by decide +kernel)
private theorem rank374 : Nat.nth Nat.Prime 373 = 2551 :=
  primeStep_sound rank373 (by decide +kernel)
private theorem rank375 : Nat.nth Nat.Prime 374 = 2557 :=
  primeStep_sound rank374 (by decide +kernel)
private theorem rank376 : Nat.nth Nat.Prime 375 = 2579 :=
  primeStep_sound rank375 (by decide +kernel)
private theorem rank377 : Nat.nth Nat.Prime 376 = 2591 :=
  primeStep_sound rank376 (by decide +kernel)
private theorem rank378 : Nat.nth Nat.Prime 377 = 2593 :=
  primeStep_sound rank377 (by decide +kernel)
private theorem rank379 : Nat.nth Nat.Prime 378 = 2609 :=
  primeStep_sound rank378 (by decide +kernel)
private theorem rank380 : Nat.nth Nat.Prime 379 = 2617 :=
  primeStep_sound rank379 (by decide +kernel)
private theorem rank381 : Nat.nth Nat.Prime 380 = 2621 :=
  primeStep_sound rank380 (by decide +kernel)
private theorem rank382 : Nat.nth Nat.Prime 381 = 2633 :=
  primeStep_sound rank381 (by decide +kernel)
private theorem rank383 : Nat.nth Nat.Prime 382 = 2647 :=
  primeStep_sound rank382 (by decide +kernel)
private theorem rank384 : Nat.nth Nat.Prime 383 = 2657 :=
  primeStep_sound rank383 (by decide +kernel)
private theorem rank385 : Nat.nth Nat.Prime 384 = 2659 :=
  primeStep_sound rank384 (by decide +kernel)
private theorem rank386 : Nat.nth Nat.Prime 385 = 2663 :=
  primeStep_sound rank385 (by decide +kernel)
private theorem rank387 : Nat.nth Nat.Prime 386 = 2671 :=
  primeStep_sound rank386 (by decide +kernel)
private theorem rank388 : Nat.nth Nat.Prime 387 = 2677 :=
  primeStep_sound rank387 (by decide +kernel)
private theorem rank389 : Nat.nth Nat.Prime 388 = 2683 :=
  primeStep_sound rank388 (by decide +kernel)
private theorem rank390 : Nat.nth Nat.Prime 389 = 2687 :=
  primeStep_sound rank389 (by decide +kernel)
private theorem rank391 : Nat.nth Nat.Prime 390 = 2689 :=
  primeStep_sound rank390 (by decide +kernel)
private theorem rank392 : Nat.nth Nat.Prime 391 = 2693 :=
  primeStep_sound rank391 (by decide +kernel)
private theorem rank393 : Nat.nth Nat.Prime 392 = 2699 :=
  primeStep_sound rank392 (by decide +kernel)
private theorem rank394 : Nat.nth Nat.Prime 393 = 2707 :=
  primeStep_sound rank393 (by decide +kernel)
private theorem rank395 : Nat.nth Nat.Prime 394 = 2711 :=
  primeStep_sound rank394 (by decide +kernel)
private theorem rank396 : Nat.nth Nat.Prime 395 = 2713 :=
  primeStep_sound rank395 (by decide +kernel)
private theorem rank397 : Nat.nth Nat.Prime 396 = 2719 :=
  primeStep_sound rank396 (by decide +kernel)
private theorem rank398 : Nat.nth Nat.Prime 397 = 2729 :=
  primeStep_sound rank397 (by decide +kernel)
private theorem rank399 : Nat.nth Nat.Prime 398 = 2731 :=
  primeStep_sound rank398 (by decide +kernel)
private theorem rank400 : Nat.nth Nat.Prime 399 = 2741 :=
  primeStep_sound rank399 (by decide +kernel)
private theorem rank401 : Nat.nth Nat.Prime 400 = 2749 :=
  primeStep_sound rank400 (by decide +kernel)
private theorem rank402 : Nat.nth Nat.Prime 401 = 2753 :=
  primeStep_sound rank401 (by decide +kernel)
private theorem rank403 : Nat.nth Nat.Prime 402 = 2767 :=
  primeStep_sound rank402 (by decide +kernel)
private theorem rank404 : Nat.nth Nat.Prime 403 = 2777 :=
  primeStep_sound rank403 (by decide +kernel)
private theorem rank405 : Nat.nth Nat.Prime 404 = 2789 :=
  primeStep_sound rank404 (by decide +kernel)
private theorem rank406 : Nat.nth Nat.Prime 405 = 2791 :=
  primeStep_sound rank405 (by decide +kernel)
private theorem rank407 : Nat.nth Nat.Prime 406 = 2797 :=
  primeStep_sound rank406 (by decide +kernel)
private theorem rank408 : Nat.nth Nat.Prime 407 = 2801 :=
  primeStep_sound rank407 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness408 : claim 408 := witness 905 6 rank408 (by decide) (by decide +kernel)
private theorem rank409 : Nat.nth Nat.Prime 408 = 2803 :=
  primeStep_sound rank408 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness409 : claim 409 := witness 856 6 rank409 (by decide) (by decide +kernel)
private theorem rank410 : Nat.nth Nat.Prime 409 = 2819 :=
  primeStep_sound rank409 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness410 : claim 410 := witness 875 6 rank410 (by decide) (by decide +kernel)
private theorem rank411 : Nat.nth Nat.Prime 410 = 2833 :=
  primeStep_sound rank410 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness411 : claim 411 := witness 1777 7 rank411 (by decide) (by decide +kernel)
private theorem rank412 : Nat.nth Nat.Prime 411 = 2837 :=
  primeStep_sound rank411 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness412 : claim 412 := witness 3555 8 rank412 (by decide) (by decide +kernel)
private theorem rank413 : Nat.nth Nat.Prime 412 = 2843 :=
  primeStep_sound rank412 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness413 : claim 413 := witness 921 6 rank413 (by decide) (by decide +kernel)
private theorem rank414 : Nat.nth Nat.Prime 413 = 2851 :=
  primeStep_sound rank413 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness414 : claim 414 := witness 920 6 rank414 (by decide) (by decide +kernel)
private theorem rank415 : Nat.nth Nat.Prime 414 = 2857 :=
  primeStep_sound rank414 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness415 : claim 415 := witness 874 6 rank415 (by decide) (by decide +kernel)
private theorem rank416 : Nat.nth Nat.Prime 415 = 2861 :=
  primeStep_sound rank415 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness416 : claim 416 := witness 15354 10 rank416 (by decide) (by decide +kernel)
private theorem rank417 : Nat.nth Nat.Prime 416 = 2879 :=
  primeStep_sound rank416 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness417 : claim 417 := witness 6335 9 rank417 (by decide) (by decide +kernel)
private theorem rank418 : Nat.nth Nat.Prime 417 = 2887 :=
  primeStep_sound rank417 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness418 : claim 418 := witness 914 6 rank418 (by decide) (by decide +kernel)
private theorem rank419 : Nat.nth Nat.Prime 418 = 2897 :=
  primeStep_sound rank418 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness419 : claim 419 := witness 1856 7 rank419 (by decide) (by decide +kernel)
private theorem rank420 : Nat.nth Nat.Prime 419 = 2903 :=
  primeStep_sound rank419 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness420 : claim 420 := witness 1806 7 rank420 (by decide) (by decide +kernel)
private theorem rank421 : Nat.nth Nat.Prime 420 = 2909 :=
  primeStep_sound rank420 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness421 : claim 421 := witness 911 6 rank421 (by decide) (by decide +kernel)
private theorem rank422 : Nat.nth Nat.Prime 421 = 2917 :=
  primeStep_sound rank421 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness422 : claim 422 := witness 4591 8 rank422 (by decide) (by decide +kernel)
private theorem rank423 : Nat.nth Nat.Prime 422 = 2927 :=
  primeStep_sound rank422 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness423 : claim 423 := witness 929 6 rank423 (by decide) (by decide +kernel)
private theorem rank424 : Nat.nth Nat.Prime 423 = 2939 :=
  primeStep_sound rank423 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness424 : claim 424 := witness 1878 7 rank424 (by decide) (by decide +kernel)
private theorem rank425 : Nat.nth Nat.Prime 424 = 2953 :=
  primeStep_sound rank424 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness425 : claim 425 := witness 3712 8 rank425 (by decide) (by decide +kernel)
private theorem rank426 : Nat.nth Nat.Prime 425 = 2957 :=
  primeStep_sound rank425 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness426 : claim 426 := witness 913 6 rank426 (by decide) (by decide +kernel)
private theorem rank427 : Nat.nth Nat.Prime 426 = 2963 :=
  primeStep_sound rank426 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness427 : claim 427 := witness 1912 7 rank427 (by decide) (by decide +kernel)
private theorem rank428 : Nat.nth Nat.Prime 427 = 2969 :=
  primeStep_sound rank427 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness428 : claim 428 := witness 927 6 rank428 (by decide) (by decide +kernel)
private theorem rank429 : Nat.nth Nat.Prime 428 = 2971 :=
  primeStep_sound rank428 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness429 : claim 429 := witness 972 6 rank429 (by decide) (by decide +kernel)
private theorem rank430 : Nat.nth Nat.Prime 429 = 2999 :=
  primeStep_sound rank429 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness430 : claim 430 := witness 1870 7 rank430 (by decide) (by decide +kernel)
private theorem rank431 : Nat.nth Nat.Prime 430 = 3001 :=
  primeStep_sound rank430 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness431 : claim 431 := witness 1923 7 rank431 (by decide) (by decide +kernel)
private theorem rank432 : Nat.nth Nat.Prime 431 = 3011 :=
  primeStep_sound rank431 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness432 : claim 432 := witness 1890 7 rank432 (by decide) (by decide +kernel)
private theorem rank433 : Nat.nth Nat.Prime 432 = 3019 :=
  primeStep_sound rank432 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness433 : claim 433 := witness 9688 9 rank433 (by decide) (by decide +kernel)
private theorem rank434 : Nat.nth Nat.Prime 433 = 3023 :=
  primeStep_sound rank433 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness434 : claim 434 := witness 10688 9 rank434 (by decide) (by decide +kernel)
private theorem rank435 : Nat.nth Nat.Prime 434 = 3037 :=
  primeStep_sound rank434 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness435 : claim 435 := witness 3896 8 rank435 (by decide) (by decide +kernel)
private theorem rank436 : Nat.nth Nat.Prime 435 = 3041 :=
  primeStep_sound rank435 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness436 : claim 436 := witness 1898 7 rank436 (by decide) (by decide +kernel)
private theorem rank437 : Nat.nth Nat.Prime 436 = 3049 :=
  primeStep_sound rank436 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness437 : claim 437 := witness 6766 9 rank437 (by decide) (by decide +kernel)
private theorem rank438 : Nat.nth Nat.Prime 437 = 3061 :=
  primeStep_sound rank437 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness438 : claim 438 := witness 1979 7 rank438 (by decide) (by decide +kernel)
private theorem rank439 : Nat.nth Nat.Prime 438 = 3067 :=
  primeStep_sound rank438 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness439 : claim 439 := witness 962 6 rank439 (by decide) (by decide +kernel)
private theorem rank440 : Nat.nth Nat.Prime 439 = 3079 :=
  primeStep_sound rank439 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness440 : claim 440 := witness 6746 9 rank440 (by decide) (by decide +kernel)
private theorem rank441 : Nat.nth Nat.Prime 440 = 3083 :=
  primeStep_sound rank440 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness441 : claim 441 := witness 1968 7 rank441 (by decide) (by decide +kernel)
private theorem rank442 : Nat.nth Nat.Prime 441 = 3089 :=
  primeStep_sound rank441 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness442 : claim 442 := witness 1960 7 rank442 (by decide) (by decide +kernel)
private theorem rank443 : Nat.nth Nat.Prime 442 = 3109 :=
  primeStep_sound rank442 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness443 : claim 443 := witness 7873 9 rank443 (by decide) (by decide +kernel)
private theorem rank444 : Nat.nth Nat.Prime 443 = 3119 :=
  primeStep_sound rank443 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness444 : claim 444 := witness 1962 7 rank444 (by decide) (by decide +kernel)
private theorem rank445 : Nat.nth Nat.Prime 444 = 3121 :=
  primeStep_sound rank444 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness445 : claim 445 := witness 4899 8 rank445 (by decide) (by decide +kernel)
private theorem rank446 : Nat.nth Nat.Prime 445 = 3137 :=
  primeStep_sound rank445 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness446 : claim 446 := witness 4982 8 rank446 (by decide) (by decide +kernel)
private theorem rank447 : Nat.nth Nat.Prime 446 = 3163 :=
  primeStep_sound rank446 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness447 : claim 447 := witness 8197 9 rank447 (by decide) (by decide +kernel)
private theorem rank448 : Nat.nth Nat.Prime 447 = 3167 :=
  primeStep_sound rank447 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness448 : claim 448 := witness 7109 9 rank448 (by decide) (by decide +kernel)
private theorem rank449 : Nat.nth Nat.Prime 448 = 3169 :=
  primeStep_sound rank448 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness449 : claim 449 := witness 13096 10 rank449 (by decide) (by decide +kernel)
private theorem rank450 : Nat.nth Nat.Prime 449 = 3181 :=
  primeStep_sound rank449 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness450 : claim 450 := witness 1048 6 rank450 (by decide) (by decide +kernel)
private theorem rank451 : Nat.nth Nat.Prime 450 = 3187 :=
  primeStep_sound rank450 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness451 : claim 451 := witness 5077 8 rank451 (by decide) (by decide +kernel)
private theorem rank452 : Nat.nth Nat.Prime 451 = 3191 :=
  primeStep_sound rank451 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness452 : claim 452 := witness 10051 9 rank452 (by decide) (by decide +kernel)
private theorem rank453 : Nat.nth Nat.Prime 452 = 3203 :=
  primeStep_sound rank452 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness453 : claim 453 := witness 1059 6 rank453 (by decide) (by decide +kernel)
private theorem rank454 : Nat.nth Nat.Prime 453 = 3209 :=
  primeStep_sound rank453 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness454 : claim 454 := witness 2046 7 rank454 (by decide) (by decide +kernel)
private theorem rank455 : Nat.nth Nat.Prime 454 = 3217 :=
  primeStep_sound rank454 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness455 : claim 455 := witness 2049 7 rank455 (by decide) (by decide +kernel)
private theorem rank456 : Nat.nth Nat.Prime 455 = 3221 :=
  primeStep_sound rank455 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness456 : claim 456 := witness 1023 6 rank456 (by decide) (by decide +kernel)
private theorem rank457 : Nat.nth Nat.Prime 456 = 3229 :=
  primeStep_sound rank456 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness457 : claim 457 := witness 1046 6 rank457 (by decide) (by decide +kernel)
private theorem rank458 : Nat.nth Nat.Prime 457 = 3251 :=
  primeStep_sound rank457 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness458 : claim 458 := witness 5148 8 rank458 (by decide) (by decide +kernel)
private theorem rank459 : Nat.nth Nat.Prime 458 = 3253 :=
  primeStep_sound rank458 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness459 : claim 459 := witness 988 6 rank459 (by decide) (by decide +kernel)
private theorem rank460 : Nat.nth Nat.Prime 459 = 3257 :=
  primeStep_sound rank459 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness460 : claim 460 := witness 5116 8 rank460 (by decide) (by decide +kernel)
private theorem rank461 : Nat.nth Nat.Prime 460 = 3259 :=
  primeStep_sound rank460 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness461 : claim 461 := witness 4150 8 rank461 (by decide) (by decide +kernel)
private theorem rank462 : Nat.nth Nat.Prime 461 = 3271 :=
  primeStep_sound rank461 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness462 : claim 462 := witness 7308 9 rank462 (by decide) (by decide +kernel)
private theorem rank463 : Nat.nth Nat.Prime 462 = 3299 :=
  primeStep_sound rank462 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness463 : claim 463 := witness 1051 6 rank463 (by decide) (by decide +kernel)
private theorem rank464 : Nat.nth Nat.Prime 463 = 3301 :=
  primeStep_sound rank463 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness464 : claim 464 := witness 1028 6 rank464 (by decide) (by decide +kernel)
private theorem rank465 : Nat.nth Nat.Prime 464 = 3307 :=
  primeStep_sound rank464 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness465 : claim 465 := witness 5219 8 rank465 (by decide) (by decide +kernel)
private theorem rank466 : Nat.nth Nat.Prime 465 = 3313 :=
  primeStep_sound rank465 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness466 : claim 466 := witness 1092 6 rank466 (by decide) (by decide +kernel)
private theorem rank467 : Nat.nth Nat.Prime 466 = 3319 :=
  primeStep_sound rank466 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness467 : claim 467 := witness 4182 8 rank467 (by decide) (by decide +kernel)
private theorem rank468 : Nat.nth Nat.Prime 467 = 3323 :=
  primeStep_sound rank467 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness468 : claim 468 := witness 1073 6 rank468 (by decide) (by decide +kernel)
private theorem rank469 : Nat.nth Nat.Prime 468 = 3329 :=
  primeStep_sound rank468 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness469 : claim 469 := witness 2210 7 rank469 (by decide) (by decide +kernel)
private theorem rank470 : Nat.nth Nat.Prime 469 = 3331 :=
  primeStep_sound rank469 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness470 : claim 470 := witness 4216 8 rank470 (by decide) (by decide +kernel)
private theorem rank471 : Nat.nth Nat.Prime 470 = 3343 :=
  primeStep_sound rank470 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness471 : claim 471 := witness 8443 9 rank471 (by decide) (by decide +kernel)
private theorem rank472 : Nat.nth Nat.Prime 471 = 3347 :=
  primeStep_sound rank471 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness472 : claim 472 := witness 2102 7 rank472 (by decide) (by decide +kernel)
private theorem rank473 : Nat.nth Nat.Prime 472 = 3359 :=
  primeStep_sound rank472 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness473 : claim 473 := witness 1115 6 rank473 (by decide) (by decide +kernel)
private theorem rank474 : Nat.nth Nat.Prime 473 = 3361 :=
  primeStep_sound rank473 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness474 : claim 474 := witness 7602 9 rank474 (by decide) (by decide +kernel)
private theorem rank475 : Nat.nth Nat.Prime 474 = 3371 :=
  primeStep_sound rank474 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness475 : claim 475 := witness 4295 8 rank475 (by decide) (by decide +kernel)
private theorem rank476 : Nat.nth Nat.Prime 475 = 3373 :=
  primeStep_sound rank475 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness476 : claim 476 := witness 2137 7 rank476 (by decide) (by decide +kernel)
private theorem rank477 : Nat.nth Nat.Prime 476 = 3389 :=
  primeStep_sound rank476 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness477 : claim 477 := witness 1087 6 rank477 (by decide) (by decide +kernel)
private theorem rank478 : Nat.nth Nat.Prime 477 = 3391 :=
  primeStep_sound rank477 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness478 : claim 478 := witness 2131 7 rank478 (by decide) (by decide +kernel)
private theorem rank479 : Nat.nth Nat.Prime 478 = 3407 :=
  primeStep_sound rank478 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness479 : claim 479 := witness 2166 7 rank479 (by decide) (by decide +kernel)
private theorem rank480 : Nat.nth Nat.Prime 479 = 3413 :=
  primeStep_sound rank479 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness480 : claim 480 := witness 4323 8 rank480 (by decide) (by decide +kernel)
private theorem rank481 : Nat.nth Nat.Prime 480 = 3433 :=
  primeStep_sound rank480 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness481 : claim 481 := witness 8767 9 rank481 (by decide) (by decide +kernel)
private theorem rank482 : Nat.nth Nat.Prime 481 = 3449 :=
  primeStep_sound rank481 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness482 : claim 482 := witness 1067 6 rank482 (by decide) (by decide +kernel)
private theorem rank483 : Nat.nth Nat.Prime 482 = 3457 :=
  primeStep_sound rank482 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness483 : claim 483 := witness 8775 9 rank483 (by decide) (by decide +kernel)
private theorem rank484 : Nat.nth Nat.Prime 483 = 3461 :=
  primeStep_sound rank483 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness484 : claim 484 := witness 5588 8 rank484 (by decide) (by decide +kernel)
private theorem rank485 : Nat.nth Nat.Prime 484 = 3463 :=
  primeStep_sound rank484 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness485 : claim 485 := witness 1100 6 rank485 (by decide) (by decide +kernel)
private theorem rank486 : Nat.nth Nat.Prime 485 = 3467 :=
  primeStep_sound rank485 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness486 : claim 486 := witness 2140 7 rank486 (by decide) (by decide +kernel)
private theorem rank487 : Nat.nth Nat.Prime 486 = 3469 :=
  primeStep_sound rank486 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness487 : claim 487 := witness 7662 9 rank487 (by decide) (by decide +kernel)
private theorem rank488 : Nat.nth Nat.Prime 487 = 3491 :=
  primeStep_sound rank487 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness488 : claim 488 := witness 5548 8 rank488 (by decide) (by decide +kernel)
private theorem rank489 : Nat.nth Nat.Prime 488 = 3499 :=
  primeStep_sound rank488 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness489 : claim 489 := witness 5493 8 rank489 (by decide) (by decide +kernel)
private theorem rank490 : Nat.nth Nat.Prime 489 = 3511 :=
  primeStep_sound rank489 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness490 : claim 490 := witness 5533 8 rank490 (by decide) (by decide +kernel)
private theorem rank491 : Nat.nth Nat.Prime 490 = 3517 :=
  primeStep_sound rank490 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness491 : claim 491 := witness 1118 6 rank491 (by decide) (by decide +kernel)
private theorem rank492 : Nat.nth Nat.Prime 491 = 3527 :=
  primeStep_sound rank491 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness492 : claim 492 := witness 11373 9 rank492 (by decide) (by decide +kernel)
private theorem rank493 : Nat.nth Nat.Prime 492 = 3529 :=
  primeStep_sound rank492 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness493 : claim 493 := witness 1146 6 rank493 (by decide) (by decide +kernel)
private theorem rank494 : Nat.nth Nat.Prime 493 = 3533 :=
  primeStep_sound rank493 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness494 : claim 494 := witness 17739 10 rank494 (by decide) (by decide +kernel)
private theorem rank495 : Nat.nth Nat.Prime 494 = 3539 :=
  primeStep_sound rank494 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness495 : claim 495 := witness 2290 7 rank495 (by decide) (by decide +kernel)
private theorem rank496 : Nat.nth Nat.Prime 495 = 3541 :=
  primeStep_sound rank495 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness496 : claim 496 := witness 1162 6 rank496 (by decide) (by decide +kernel)
private theorem rank497 : Nat.nth Nat.Prime 496 = 3547 :=
  primeStep_sound rank496 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness497 : claim 497 := witness 1158 6 rank497 (by decide) (by decide +kernel)
private theorem rank498 : Nat.nth Nat.Prime 497 = 3557 :=
  primeStep_sound rank497 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness498 : claim 498 := witness 7903 9 rank498 (by decide) (by decide +kernel)
private theorem rank499 : Nat.nth Nat.Prime 498 = 3559 :=
  primeStep_sound rank498 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness499 : claim 499 := witness 7944 9 rank499 (by decide) (by decide +kernel)
private theorem rank500 : Nat.nth Nat.Prime 499 = 3571 :=
  primeStep_sound rank499 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness500 : claim 500 := witness 4572 8 rank500 (by decide) (by decide +kernel)
private theorem rank501 : Nat.nth Nat.Prime 500 = 3581 :=
  primeStep_sound rank500 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness501 : claim 501 := witness 5680 8 rank501 (by decide) (by decide +kernel)
private theorem rank502 : Nat.nth Nat.Prime 501 = 3583 :=
  primeStep_sound rank501 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness502 : claim 502 := witness 2303 7 rank502 (by decide) (by decide +kernel)
private theorem rank503 : Nat.nth Nat.Prime 502 = 3593 :=
  primeStep_sound rank502 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness503 : claim 503 := witness 1139 6 rank503 (by decide) (by decide +kernel)
private theorem rank504 : Nat.nth Nat.Prime 503 = 3607 :=
  primeStep_sound rank503 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness504 : claim 504 := witness 4656 8 rank504 (by decide) (by decide +kernel)
private theorem rank505 : Nat.nth Nat.Prime 504 = 3613 :=
  primeStep_sound rank504 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness505 : claim 505 := witness 14954 10 rank505 (by decide) (by decide +kernel)
private theorem rank506 : Nat.nth Nat.Prime 505 = 3617 :=
  primeStep_sound rank505 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness506 : claim 506 := witness 5788 8 rank506 (by decide) (by decide +kernel)
private theorem rank507 : Nat.nth Nat.Prime 506 = 3623 :=
  primeStep_sound rank506 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness507 : claim 507 := witness 8121 9 rank507 (by decide) (by decide +kernel)
private theorem rank508 : Nat.nth Nat.Prime 507 = 3631 :=
  primeStep_sound rank507 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness508 : claim 508 := witness 4538 8 rank508 (by decide) (by decide +kernel)
private theorem rank509 : Nat.nth Nat.Prime 508 = 3637 :=
  primeStep_sound rank508 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness509 : claim 509 := witness 4672 8 rank509 (by decide) (by decide +kernel)
private theorem rank510 : Nat.nth Nat.Prime 509 = 3643 :=
  primeStep_sound rank509 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness510 : claim 510 := witness 1160 6 rank510 (by decide) (by decide +kernel)
private theorem rank511 : Nat.nth Nat.Prime 510 = 3659 :=
  primeStep_sound rank510 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness511 : claim 511 := witness 1183 6 rank511 (by decide) (by decide +kernel)
private theorem rank512 : Nat.nth Nat.Prime 511 = 3671 :=
  primeStep_sound rank511 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness512 : claim 512 := witness 2372 7 rank512 (by decide) (by decide +kernel)
private theorem rank513 : Nat.nth Nat.Prime 512 = 3673 :=
  primeStep_sound rank512 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness513 : claim 513 := witness 12719 10 rank513 (by decide) (by decide +kernel)
private theorem rank514 : Nat.nth Nat.Prime 513 = 3677 :=
  primeStep_sound rank513 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness514 : claim 514 := witness 1189 6 rank514 (by decide) (by decide +kernel)
private theorem rank515 : Nat.nth Nat.Prime 514 = 3691 :=
  primeStep_sound rank514 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness515 : claim 515 := witness 15148 10 rank515 (by decide) (by decide +kernel)
private theorem rank516 : Nat.nth Nat.Prime 515 = 3697 :=
  primeStep_sound rank515 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness516 : claim 516 := witness 9275 9 rank516 (by decide) (by decide +kernel)
private theorem rank517 : Nat.nth Nat.Prime 516 = 3701 :=
  primeStep_sound rank516 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness517 : claim 517 := witness 1181 6 rank517 (by decide) (by decide +kernel)
private theorem rank518 : Nat.nth Nat.Prime 517 = 3709 :=
  primeStep_sound rank517 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness518 : claim 518 := witness 1152 6 rank518 (by decide) (by decide +kernel)
private theorem rank519 : Nat.nth Nat.Prime 518 = 3719 :=
  primeStep_sound rank518 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness519 : claim 519 := witness 2344 7 rank519 (by decide) (by decide +kernel)
private theorem rank520 : Nat.nth Nat.Prime 519 = 3727 :=
  primeStep_sound rank519 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness520 : claim 520 := witness 1188 6 rank520 (by decide) (by decide +kernel)
private theorem rank521 : Nat.nth Nat.Prime 520 = 3733 :=
  primeStep_sound rank520 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness521 : claim 521 := witness 5985 9 rank521 (by decide) (by decide +kernel)
private theorem rank522 : Nat.nth Nat.Prime 521 = 3739 :=
  primeStep_sound rank521 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness522 : claim 522 := witness 2379 7 rank522 (by decide) (by decide +kernel)
private theorem rank523 : Nat.nth Nat.Prime 522 = 3761 :=
  primeStep_sound rank522 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness523 : claim 523 := witness 1221 6 rank523 (by decide) (by decide +kernel)
private theorem rank524 : Nat.nth Nat.Prime 523 = 3767 :=
  primeStep_sound rank523 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness524 : claim 524 := witness 1225 6 rank524 (by decide) (by decide +kernel)
private theorem rank525 : Nat.nth Nat.Prime 524 = 3769 :=
  primeStep_sound rank524 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness525 : claim 525 := witness 1172 6 rank525 (by decide) (by decide +kernel)
private theorem rank526 : Nat.nth Nat.Prime 525 = 3779 :=
  primeStep_sound rank525 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness526 : claim 526 := witness 2390 7 rank526 (by decide) (by decide +kernel)
private theorem rank527 : Nat.nth Nat.Prime 526 = 3793 :=
  primeStep_sound rank526 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness527 : claim 527 := witness 5999 9 rank527 (by decide) (by decide +kernel)
private theorem rank528 : Nat.nth Nat.Prime 527 = 3797 :=
  primeStep_sound rank527 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness528 : claim 528 := witness 4963 8 rank528 (by decide) (by decide +kernel)
private theorem rank529 : Nat.nth Nat.Prime 528 = 3803 :=
  primeStep_sound rank528 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness529 : claim 529 := witness 2346 7 rank529 (by decide) (by decide +kernel)
private theorem rank530 : Nat.nth Nat.Prime 529 = 3821 :=
  primeStep_sound rank529 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness530 : claim 530 := witness 6098 9 rank530 (by decide) (by decide +kernel)
private theorem rank531 : Nat.nth Nat.Prime 530 = 3823 :=
  primeStep_sound rank530 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness531 : claim 531 := witness 2437 7 rank531 (by decide) (by decide +kernel)
private theorem rank532 : Nat.nth Nat.Prime 531 = 3833 :=
  primeStep_sound rank531 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness532 : claim 532 := witness 1281 6 rank532 (by decide) (by decide +kernel)
private theorem rank533 : Nat.nth Nat.Prime 532 = 3847 :=
  primeStep_sound rank532 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness533 : claim 533 := witness 1204 6 rank533 (by decide) (by decide +kernel)
private theorem rank534 : Nat.nth Nat.Prime 533 = 3851 :=
  primeStep_sound rank533 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness534 : claim 534 := witness 1173 6 rank534 (by decide) (by decide +kernel)
private theorem rank535 : Nat.nth Nat.Prime 534 = 3853 :=
  primeStep_sound rank534 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness535 : claim 535 := witness 4852 8 rank535 (by decide) (by decide +kernel)
private theorem rank536 : Nat.nth Nat.Prime 535 = 3863 :=
  primeStep_sound rank535 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness536 : claim 536 := witness 4989 8 rank536 (by decide) (by decide +kernel)
private theorem rank537 : Nat.nth Nat.Prime 536 = 3877 :=
  primeStep_sound rank536 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness537 : claim 537 := witness 2569 7 rank537 (by decide) (by decide +kernel)
private theorem rank538 : Nat.nth Nat.Prime 537 = 3881 :=
  primeStep_sound rank537 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness538 : claim 538 := witness 2428 7 rank538 (by decide) (by decide +kernel)
private theorem rank539 : Nat.nth Nat.Prime 538 = 3889 :=
  primeStep_sound rank538 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness539 : claim 539 := witness 2483 7 rank539 (by decide) (by decide +kernel)
private theorem rank540 : Nat.nth Nat.Prime 539 = 3907 :=
  primeStep_sound rank539 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness540 : claim 540 := witness 8714 9 rank540 (by decide) (by decide +kernel)
private theorem rank541 : Nat.nth Nat.Prime 540 = 3911 :=
  primeStep_sound rank540 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness541 : claim 541 := witness 8673 9 rank541 (by decide) (by decide +kernel)
private theorem rank542 : Nat.nth Nat.Prime 541 = 3917 :=
  primeStep_sound rank541 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness542 : claim 542 := witness 1277 6 rank542 (by decide) (by decide +kernel)
private theorem rank543 : Nat.nth Nat.Prime 542 = 3919 :=
  primeStep_sound rank542 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness543 : claim 543 := witness 1264 6 rank543 (by decide) (by decide +kernel)
private theorem rank544 : Nat.nth Nat.Prime 543 = 3923 :=
  primeStep_sound rank543 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness544 : claim 544 := witness 2522 7 rank544 (by decide) (by decide +kernel)
private theorem rank545 : Nat.nth Nat.Prime 544 = 3929 :=
  primeStep_sound rank544 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness545 : claim 545 := witness 8817 9 rank545 (by decide) (by decide +kernel)
private theorem rank546 : Nat.nth Nat.Prime 545 = 3931 :=
  primeStep_sound rank545 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness546 : claim 546 := witness 10073 9 rank546 (by decide) (by decide +kernel)
private theorem rank547 : Nat.nth Nat.Prime 546 = 3943 :=
  primeStep_sound rank546 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness547 : claim 547 := witness 4954 8 rank547 (by decide) (by decide +kernel)
private theorem rank548 : Nat.nth Nat.Prime 547 = 3947 :=
  primeStep_sound rank547 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness548 : claim 548 := witness 2604 7 rank548 (by decide) (by decide +kernel)
private theorem rank549 : Nat.nth Nat.Prime 548 = 3967 :=
  primeStep_sound rank548 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness549 : claim 549 := witness 4998 8 rank549 (by decide) (by decide +kernel)
private theorem rank550 : Nat.nth Nat.Prime 549 = 3989 :=
  primeStep_sound rank549 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness550 : claim 550 := witness 10004 9 rank550 (by decide) (by decide +kernel)
private theorem rank551 : Nat.nth Nat.Prime 550 = 4001 :=
  primeStep_sound rank550 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness551 : claim 551 := witness 2520 7 rank551 (by decide) (by decide +kernel)
private theorem rank552 : Nat.nth Nat.Prime 551 = 4003 :=
  primeStep_sound rank551 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness552 : claim 552 := witness 1322 6 rank552 (by decide) (by decide +kernel)
private theorem rank553 : Nat.nth Nat.Prime 552 = 4007 :=
  primeStep_sound rank552 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness553 : claim 553 := witness 1271 6 rank553 (by decide) (by decide +kernel)
private theorem rank554 : Nat.nth Nat.Prime 553 = 4013 :=
  primeStep_sound rank553 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness554 : claim 554 := witness 1287 6 rank554 (by decide) (by decide +kernel)
private theorem rank555 : Nat.nth Nat.Prime 554 = 4019 :=
  primeStep_sound rank554 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness555 : claim 555 := witness 6392 9 rank555 (by decide) (by decide +kernel)
private theorem rank556 : Nat.nth Nat.Prime 555 = 4021 :=
  primeStep_sound rank555 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness556 : claim 556 := witness 1268 6 rank556 (by decide) (by decide +kernel)
private theorem rank557 : Nat.nth Nat.Prime 556 = 4027 :=
  primeStep_sound rank556 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness557 : claim 557 := witness 1276 6 rank557 (by decide) (by decide +kernel)
private theorem rank558 : Nat.nth Nat.Prime 557 = 4049 :=
  primeStep_sound rank557 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness558 : claim 558 := witness 14168 10 rank558 (by decide) (by decide +kernel)
private theorem rank559 : Nat.nth Nat.Prime 558 = 4051 :=
  primeStep_sound rank558 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness559 : claim 559 := witness 1278 6 rank559 (by decide) (by decide +kernel)
private theorem rank560 : Nat.nth Nat.Prime 559 = 4057 :=
  primeStep_sound rank559 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness560 : claim 560 := witness 1310 6 rank560 (by decide) (by decide +kernel)
private theorem rank561 : Nat.nth Nat.Prime 560 = 4073 :=
  primeStep_sound rank560 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness561 : claim 561 := witness 9069 9 rank561 (by decide) (by decide +kernel)
private theorem rank562 : Nat.nth Nat.Prime 561 = 4079 :=
  primeStep_sound rank561 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness562 : claim 562 := witness 2656 7 rank562 (by decide) (by decide +kernel)
private theorem rank563 : Nat.nth Nat.Prime 562 = 4091 :=
  primeStep_sound rank562 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness563 : claim 563 := witness 13117 10 rank563 (by decide) (by decide +kernel)
private theorem rank564 : Nat.nth Nat.Prime 563 = 4093 :=
  primeStep_sound rank563 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness564 : claim 564 := witness 1298 6 rank564 (by decide) (by decide +kernel)
private theorem rank565 : Nat.nth Nat.Prime 564 = 4099 :=
  primeStep_sound rank564 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness565 : claim 565 := witness 6407 9 rank565 (by decide) (by decide +kernel)
private theorem rank566 : Nat.nth Nat.Prime 565 = 4111 :=
  primeStep_sound rank565 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness566 : claim 566 := witness 6489 9 rank566 (by decide) (by decide +kernel)
private theorem rank567 : Nat.nth Nat.Prime 566 = 4127 :=
  primeStep_sound rank566 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness567 : claim 567 := witness 1309 6 rank567 (by decide) (by decide +kernel)
private theorem rank568 : Nat.nth Nat.Prime 567 = 4129 :=
  primeStep_sound rank567 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness568 : claim 568 := witness 5232 8 rank568 (by decide) (by decide +kernel)
private theorem rank569 : Nat.nth Nat.Prime 568 = 4133 :=
  primeStep_sound rank568 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness569 : claim 569 := witness 2776 7 rank569 (by decide) (by decide +kernel)
private theorem rank570 : Nat.nth Nat.Prime 569 = 4139 :=
  primeStep_sound rank569 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness570 : claim 570 := witness 2612 7 rank570 (by decide) (by decide +kernel)
private theorem rank571 : Nat.nth Nat.Prime 570 = 4153 :=
  primeStep_sound rank570 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness571 : claim 571 := witness 2643 7 rank571 (by decide) (by decide +kernel)
private theorem rank572 : Nat.nth Nat.Prime 571 = 4157 :=
  primeStep_sound rank571 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness572 : claim 572 := witness 22482 10 rank572 (by decide) (by decide +kernel)
private theorem rank573 : Nat.nth Nat.Prime 572 = 4159 :=
  primeStep_sound rank572 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness573 : claim 573 := witness 1290 6 rank573 (by decide) (by decide +kernel)
private theorem rank574 : Nat.nth Nat.Prime 573 = 4177 :=
  primeStep_sound rank573 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness574 : claim 574 := witness 2705 7 rank574 (by decide) (by decide +kernel)
private theorem rank575 : Nat.nth Nat.Prime 574 = 4201 :=
  primeStep_sound rank574 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness575 : claim 575 := witness 5394 8 rank575 (by decide) (by decide +kernel)
private theorem rank576 : Nat.nth Nat.Prime 575 = 4211 :=
  primeStep_sound rank575 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness576 : claim 576 := witness 1335 6 rank576 (by decide) (by decide +kernel)
private theorem rank577 : Nat.nth Nat.Prime 576 = 4217 :=
  primeStep_sound rank576 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness577 : claim 577 := witness 2646 7 rank577 (by decide) (by decide +kernel)
private theorem rank578 : Nat.nth Nat.Prime 577 = 4219 :=
  primeStep_sound rank577 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness578 : claim 578 := witness 1358 6 rank578 (by decide) (by decide +kernel)
private theorem rank579 : Nat.nth Nat.Prime 578 = 4229 :=
  primeStep_sound rank578 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness579 : claim 579 := witness 5479 8 rank579 (by decide) (by decide +kernel)
private theorem rank580 : Nat.nth Nat.Prime 579 = 4231 :=
  primeStep_sound rank579 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness580 : claim 580 := witness 6733 9 rank580 (by decide) (by decide +kernel)
private theorem rank581 : Nat.nth Nat.Prime 580 = 4241 :=
  primeStep_sound rank580 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness581 : claim 581 := witness 2704 7 rank581 (by decide) (by decide +kernel)
private theorem rank582 : Nat.nth Nat.Prime 581 = 4243 :=
  primeStep_sound rank581 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness582 : claim 582 := witness 1336 6 rank582 (by decide) (by decide +kernel)
private theorem rank583 : Nat.nth Nat.Prime 582 = 4253 :=
  primeStep_sound rank582 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness583 : claim 583 := witness 6722 9 rank583 (by decide) (by decide +kernel)
private theorem rank584 : Nat.nth Nat.Prime 583 = 4259 :=
  primeStep_sound rank583 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness584 : claim 584 := witness 5409 8 rank584 (by decide) (by decide +kernel)
private theorem rank585 : Nat.nth Nat.Prime 584 = 4261 :=
  primeStep_sound rank584 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness585 : claim 585 := witness 2715 7 rank585 (by decide) (by decide +kernel)
private theorem rank586 : Nat.nth Nat.Prime 585 = 4271 :=
  primeStep_sound rank585 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness586 : claim 586 := witness 2772 7 rank586 (by decide) (by decide +kernel)
private theorem rank587 : Nat.nth Nat.Prime 586 = 4273 :=
  primeStep_sound rank586 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness587 : claim 587 := witness 9568 9 rank587 (by decide) (by decide +kernel)
private theorem rank588 : Nat.nth Nat.Prime 587 = 4283 :=
  primeStep_sound rank587 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness588 : claim 588 := witness 9461 9 rank588 (by decide) (by decide +kernel)
private theorem rank589 : Nat.nth Nat.Prime 588 = 4289 :=
  primeStep_sound rank588 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness589 : claim 589 := witness 6716 9 rank589 (by decide) (by decide +kernel)
private theorem rank590 : Nat.nth Nat.Prime 589 = 4297 :=
  primeStep_sound rank589 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness590 : claim 590 := witness 1372 6 rank590 (by decide) (by decide +kernel)
private theorem rank591 : Nat.nth Nat.Prime 590 = 4327 :=
  primeStep_sound rank590 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness591 : claim 591 := witness 5442 8 rank591 (by decide) (by decide +kernel)
private theorem rank592 : Nat.nth Nat.Prime 591 = 4337 :=
  primeStep_sound rank591 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness592 : claim 592 := witness 2720 7 rank592 (by decide) (by decide +kernel)
private theorem rank593 : Nat.nth Nat.Prime 592 = 4339 :=
  primeStep_sound rank592 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness593 : claim 593 := witness 5482 8 rank593 (by decide) (by decide +kernel)
private theorem rank594 : Nat.nth Nat.Prime 593 = 4349 :=
  primeStep_sound rank593 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness594 : claim 594 := witness 1373 6 rank594 (by decide) (by decide +kernel)
private theorem rank595 : Nat.nth Nat.Prime 594 = 4357 :=
  primeStep_sound rank594 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness595 : claim 595 := witness 2699 7 rank595 (by decide) (by decide +kernel)
private theorem rank596 : Nat.nth Nat.Prime 595 = 4363 :=
  primeStep_sound rank595 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness596 : claim 596 := witness 1364 6 rank596 (by decide) (by decide +kernel)
private theorem rank597 : Nat.nth Nat.Prime 596 = 4373 :=
  primeStep_sound rank596 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness597 : claim 597 := witness 11208 9 rank597 (by decide) (by decide +kernel)
private theorem rank598 : Nat.nth Nat.Prime 597 = 4391 :=
  primeStep_sound rank597 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness598 : claim 598 := witness 11322 9 rank598 (by decide) (by decide +kernel)
private theorem rank599 : Nat.nth Nat.Prime 598 = 4397 :=
  primeStep_sound rank598 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness599 : claim 599 := witness 2736 7 rank599 (by decide) (by decide +kernel)
private theorem rank600 : Nat.nth Nat.Prime 599 = 4409 :=
  primeStep_sound rank599 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness600 : claim 600 := witness 2792 7 rank600 (by decide) (by decide +kernel)
private theorem rank601 : Nat.nth Nat.Prime 600 = 4421 :=
  primeStep_sound rank600 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness601 : claim 601 := witness 1379 6 rank601 (by decide) (by decide +kernel)
private theorem rank602 : Nat.nth Nat.Prime 601 = 4423 :=
  primeStep_sound rank601 (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem witness602 : claim 602 := witness 11203 9 rank602 (by decide) (by decide +kernel)

private theorem block0 (n : ℕ) (hl : 408 ≤ n) (hu : n ≤ 437) : claim n := by
  interval_cases n
  · exact witness408
  · exact witness409
  · exact witness410
  · exact witness411
  · exact witness412
  · exact witness413
  · exact witness414
  · exact witness415
  · exact witness416
  · exact witness417
  · exact witness418
  · exact witness419
  · exact witness420
  · exact witness421
  · exact witness422
  · exact witness423
  · exact witness424
  · exact witness425
  · exact witness426
  · exact witness427
  · exact witness428
  · exact witness429
  · exact witness430
  · exact witness431
  · exact witness432
  · exact witness433
  · exact witness434
  · exact witness435
  · exact witness436
  · exact witness437

private theorem block1 (n : ℕ) (hl : 438 ≤ n) (hu : n ≤ 467) : claim n := by
  interval_cases n
  · exact witness438
  · exact witness439
  · exact witness440
  · exact witness441
  · exact witness442
  · exact witness443
  · exact witness444
  · exact witness445
  · exact witness446
  · exact witness447
  · exact witness448
  · exact witness449
  · exact witness450
  · exact witness451
  · exact witness452
  · exact witness453
  · exact witness454
  · exact witness455
  · exact witness456
  · exact witness457
  · exact witness458
  · exact witness459
  · exact witness460
  · exact witness461
  · exact witness462
  · exact witness463
  · exact witness464
  · exact witness465
  · exact witness466
  · exact witness467

private theorem block2 (n : ℕ) (hl : 468 ≤ n) (hu : n ≤ 497) : claim n := by
  interval_cases n
  · exact witness468
  · exact witness469
  · exact witness470
  · exact witness471
  · exact witness472
  · exact witness473
  · exact witness474
  · exact witness475
  · exact witness476
  · exact witness477
  · exact witness478
  · exact witness479
  · exact witness480
  · exact witness481
  · exact witness482
  · exact witness483
  · exact witness484
  · exact witness485
  · exact witness486
  · exact witness487
  · exact witness488
  · exact witness489
  · exact witness490
  · exact witness491
  · exact witness492
  · exact witness493
  · exact witness494
  · exact witness495
  · exact witness496
  · exact witness497

private theorem block3 (n : ℕ) (hl : 498 ≤ n) (hu : n ≤ 527) : claim n := by
  interval_cases n
  · exact witness498
  · exact witness499
  · exact witness500
  · exact witness501
  · exact witness502
  · exact witness503
  · exact witness504
  · exact witness505
  · exact witness506
  · exact witness507
  · exact witness508
  · exact witness509
  · exact witness510
  · exact witness511
  · exact witness512
  · exact witness513
  · exact witness514
  · exact witness515
  · exact witness516
  · exact witness517
  · exact witness518
  · exact witness519
  · exact witness520
  · exact witness521
  · exact witness522
  · exact witness523
  · exact witness524
  · exact witness525
  · exact witness526
  · exact witness527

private theorem block4 (n : ℕ) (hl : 528 ≤ n) (hu : n ≤ 557) : claim n := by
  interval_cases n
  · exact witness528
  · exact witness529
  · exact witness530
  · exact witness531
  · exact witness532
  · exact witness533
  · exact witness534
  · exact witness535
  · exact witness536
  · exact witness537
  · exact witness538
  · exact witness539
  · exact witness540
  · exact witness541
  · exact witness542
  · exact witness543
  · exact witness544
  · exact witness545
  · exact witness546
  · exact witness547
  · exact witness548
  · exact witness549
  · exact witness550
  · exact witness551
  · exact witness552
  · exact witness553
  · exact witness554
  · exact witness555
  · exact witness556
  · exact witness557

private theorem block5 (n : ℕ) (hl : 558 ≤ n) (hu : n ≤ 587) : claim n := by
  interval_cases n
  · exact witness558
  · exact witness559
  · exact witness560
  · exact witness561
  · exact witness562
  · exact witness563
  · exact witness564
  · exact witness565
  · exact witness566
  · exact witness567
  · exact witness568
  · exact witness569
  · exact witness570
  · exact witness571
  · exact witness572
  · exact witness573
  · exact witness574
  · exact witness575
  · exact witness576
  · exact witness577
  · exact witness578
  · exact witness579
  · exact witness580
  · exact witness581
  · exact witness582
  · exact witness583
  · exact witness584
  · exact witness585
  · exact witness586
  · exact witness587

private theorem block6 (n : ℕ) (hl : 588 ≤ n) (hu : n ≤ 602) : claim n := by
  interval_cases n
  · exact witness588
  · exact witness589
  · exact witness590
  · exact witness591
  · exact witness592
  · exact witness593
  · exact witness594
  · exact witness595
  · exact witness596
  · exact witness597
  · exact witness598
  · exact witness599
  · exact witness600
  · exact witness601
  · exact witness602

theorem OMA.solution : OMA.R_oeis_a252668_R1_H1_R1.H2 := by
  intro n hn hu
  obtain ⟨j, hj, hl, hh⟩ : ∃ j ≤ 6,
      408 + j * 30 ≤ n ∧ n < 408 + (j + 1) * 30 :=
    ⟨(n - 408) / 30, by omega, by omega, by omega⟩
  interval_cases j
  · exact block0 n (by omega) (by omega)
  · exact block1 n (by omega) (by omega)
  · exact block2 n (by omega) (by omega)
  · exact block3 n (by omega) (by omega)
  · exact block4 n (by omega) (by omega)
  · exact block5 n (by omega) (by omega)
  · exact block6 n (by omega) (by omega)
