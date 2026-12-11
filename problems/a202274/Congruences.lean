import Mathlib

open Finset

namespace A202274

private theorem pair_geometric (p k : ℕ) :
    (∑ i ∈ range (2*k+1), p^i) = 1+p*(p+1)*(∑ i ∈ range k, (p^2)^i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ, pow_succ p (2*k+1), pow_succ p (2*k), pow_mul]
    ring

private theorem sum_square_powers_mod (p k q : ℕ) (h : p^2 ≡ 1 [MOD q]) :
    (∑ i ∈ range k, (p^2)^i) ≡ k [MOD q] := by
  induction k with
  | zero => simpa only [range_zero, sum_empty] using (Nat.ModEq.refl 0 : 0 ≡ 0 [MOD q])
  | succ k ih =>
    rw [sum_range_succ]
    exact ih.add (by simpa using h.pow k)

/-- A solution of the divisor-sum equation must obey one of these four
prime and exponent residue combinations, and the indicated divisibility. -/
theorem necessary_congruences {p k m : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    4 ≤ m ∧ ((p%16 = 1 ∧ k%8 = 7) ∨ (p%16 = 5 ∧ k%8 = 1) ∨
      (p%16 = 9 ∧ k%8 = 3) ∨ (p%16 = 13 ∧ k%8 = 5)) ∧
      p*((p+1)/2) ∣ 2^(m-1)-1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, pair_geometric] at h
  let S := ∑ i ∈ range k, (p^2)^i
  change 1+p*(p+1)*S = 2^m-1 at h
  have heq : 2^m = 2+p*(p+1)*S := by
    have := Nat.one_le_two_pow (n := m)
    omega
  have hS : 1 ≤ S := by
    have hh := Finset.single_le_sum (f := fun i : ℕ => (p^2)^i)
      (fun i _ => Nat.zero_le _) (show 0 ∈ range k from mem_range.mpr hk)
    rw [pow_zero] at hh
    exact hh
  have hm : 4 ≤ m := by
    have hl := Nat.mul_le_mul_left (p*(p+1)) hS
    rw [Nat.mul_one] at hl
    have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
    have hpp := Nat.mul_le_mul hp3 (show 4 ≤ p+1 by omega)
    by_contra! hsmall
    have hb : 2^m ≤ (2:ℕ)^3 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hb hpp
    omega
  have hodd := Nat.odd_iff.mp ho
  have hrp : p%8 < 8 := Nat.mod_lt _ (by decide)
  have hpar : p%8%2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8), hodd]
  have hsq : p^2 ≡ 1 [MOD 8] := by
    apply ((Nat.mod_modEq p 8).pow 2).symm.trans
    generalize p%8 = r at hrp hpar ⊢
    interval_cases r <;> first | decide | omega
  have hS8 : S ≡ k [MOD 8] := sum_square_powers_mod p k 8 hsq
  have hp2 : p+1 = 2*((p+1)/2) := by omega
  have hm1 : m-1+1 = m := Nat.sub_add_cancel (by omega)
  have he2 : 2*2^(m-1) = 2*(1+p*((p+1)/2)*S) := by
    rw [← pow_succ', hm1, heq]
    have heprod : p*(p+1)*S = 2*(p*((p+1)/2)*S) := calc
      _ = p*(2*((p+1)/2))*S := congrArg (fun a => p*a*S) hp2
      _ = _ := by ring
    rw [heprod]
    ring
  have he3 := mul_left_cancel₀ (by decide : (2 : ℕ) ≠ 0) he2
  have he8 : 2^(m-1) ≡ 0 [MOD 8] :=
    Nat.modEq_zero_iff_dvd.mpr (show 2^3 ∣ 2^(m-1) from pow_dvd_pow 2 (by omega))
  rw [he3] at he8
  let r := p%16
  let t := k%8
  have hrw : (r+1)/2 ≡ (p+1)/2 [MOD 8] := by
    have hew : (p+1)/2 = (r+1)/2+8*(p/16) := by
      have hh := Nat.mod_add_div p 16
      dsimp [r]
      omega
    rw [hew]
    have hz : 8*(p/16) ≡ 0 [MOD 8] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hsum := hz.add_left ((r+1)/2)
    rw [Nat.add_zero] at hsum
    exact hsum.symm
  have hr : r ≡ p [MOD 8] := Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)
  have ht : t ≡ k [MOD 8] := Nat.mod_modEq _ _
  have hred : 1+r*((r+1)/2)*t ≡ 0 [MOD 8] :=
    ((((hr.mul hrw).mul ht).trans (hS8.mul_left _).symm).add_left 1).trans he8
  change (1+r*((r+1)/2)*t)%8 = 0 at hred
  have hrlt : r < 16 := Nat.mod_lt _ (by decide)
  have htlt : t < 8 := Nat.mod_lt _ (by decide)
  have hro : r%2 = 1 := by dsimp [r]; rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16), hodd]
  have hc : (r = 1 ∧ t = 7) ∨ (r = 5 ∧ t = 1) ∨
      (r = 9 ∧ t = 3) ∨ (r = 13 ∧ t = 5) := by
    clear_value r t
    interval_cases r <;> interval_cases t <;> first | decide | omega
  exact ⟨hm, hc, ⟨S, by omega⟩⟩

/-- The order restriction can be applied modulo any divisor of the
modulus in the necessary congruences. -/
theorem order_divides_exponent_minus_one {p k m d : ℕ} (hp : p.Prime)
    (ho : Odd p) (hk : 0 < k)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1)
    (hd : d ∣ p*((p+1)/2)) : orderOf (2 : ZMod d) ∣ m-1 := by
  have hdvd := hd.trans (necessary_congruences hp ho hk h).2.2
  have hmod := (Nat.modEq_zero_iff_dvd.mpr hdvd).add_right 1
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, zero_add] at hmod
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  apply orderOf_dvd_iff_pow_eq_one.mpr
  simpa using hcast

private theorem odd_divisor_mod_eight {d m : ℕ} (hod : Odd d) (hm : 0 < m)
    (hme : Even m) (hd : d ∣ 2^(m-1)-1) : d%8 = 1 ∨ d%8 = 7 := by
  obtain ⟨j, hj⟩ := hme
  have hm1 : m-1+1 = m := Nat.sub_add_cancel hm
  have hmod := (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, zero_add] at hmod
  have hs : ((2 : ℕ)^j)^2 ≡ 2 [MOD d] := by
    rw [← pow_mul, mul_two, ← hj, ← hm1, pow_succ]
    simpa using hmod.mul_right 2
  have hsZ : (((2 : ℤ)^j)^2) % (d : ℤ) = 2 % (d : ℤ) := by
    exact_mod_cast hs
  have hcop : Nat.Coprime (2^j) d := (Nat.coprime_two_left.mpr hod).pow_left j
  have hg : ((2 : ℤ)^j).gcd d = 1 := by exact_mod_cast hcop
  have hsymbol := (jacobiSym.mod_left' hsZ).symm.trans (jacobiSym.sq_one' hg)
  rw [jacobiSym.at_two hod, ZMod.χ₈_nat_eq_if_mod_eight, Nat.odd_iff.mp hod] at hsymbol
  by_contra! hno
  simp [hno] at hsymbol

/-- An even binary exponent leaves only the first prime-residue class. -/
theorem even_binary_exponent {p k m : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) (hme : Even m) :
    p%16 = 1 ∧ k%8 = 7 := by
  obtain ⟨hm, hcases, hd⟩ := necessary_congruences hp ho hk h
  have hrp := odd_divisor_mod_eight ho (by omega : 0 < m) hme
    ((dvd_mul_right p ((p+1)/2)).trans hd)
  have hw : Odd ((p+1)/2) := by
    have hh := Nat.mod_mod_of_dvd p (show 4 ∣ 16 by decide)
    rcases hcases with h1 | h1 | h1 | h1 <;>
      rw [h1.1] at hh <;> apply Nat.odd_iff.mpr <;> omega
  have hrw := odd_divisor_mod_eight hw (by omega : 0 < m) hme
    ((dvd_mul_left ((p+1)/2) p).trans hd)
  exact hcases.elim id fun hother => by
    rcases hother with h5 | h9 | h13 <;> omega

private theorem divisor_mersenne_mod_prime {m : ℕ} (hm : m.Prime) (d : ℕ) :
    d ∣ 2^m-1 → 1 ≡ d [MOD m] := by
  induction d using Nat.recOnMul with
  | zero =>
    intro h
    have hpow : 1 < 2^m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hm.ne_zero
    have := Nat.zero_dvd.mp h
    omega
  | one => exact fun _ => Nat.ModEq.refl _
  | prime r hr =>
    intro hd
    let _ : Fact r.Prime := ⟨hr⟩
    have hpow : (2 : ZMod r)^m = 1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hd
      rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        sub_eq_zero] at hz
    have htwo : (2 : ZMod r) ≠ 1 := by
      intro h
      have hz : (1 : ZMod r) = 0 := by linear_combination h
      exact one_ne_zero hz
    have ho := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have he := (hm.eq_one_or_self_of_dvd _ ho).resolve_left (mt orderOf_eq_one_iff.mp htwo)
    have h0 : (2 : ZMod r) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hm.ne_zero] at hpow
      exact zero_ne_one hpow
    have hdiv := ZMod.orderOf_dvd_card_sub_one h0
    rw [he] at hdiv
    exact (Nat.modEq_iff_dvd' hr.one_lt.le).mpr hdiv
  | mul a b ha hb =>
    intro hd
    simpa using (ha ((dvd_mul_right a b).trans hd)).mul (hb ((dvd_mul_left b a).trans hd))

private theorem geom_sum_dvd_of_length_dvd (p : ℕ) {d n : ℕ} (hd : d ∣ n) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range n, p^i := by
  obtain ⟨j, rfl⟩ := hd
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, show
      (∑ i ∈ range d, p^(d*j+i)) = p^(d*j) * ∑ i ∈ range d, p^i by
        simp only [pow_add, Finset.mul_sum]]
    exact ih.add (dvd_mul_left _ _)

/-- For a prime binary exponent, every geometric subsum indexed by a
divisor of the full length is one modulo the binary exponent. -/
theorem prime_binary_exponent_subsum_mod {p k m d : ℕ} (hp : p.Prime) (hm : m.Prime)
    (hd : d ∣ 2*k+1) (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    1 ≡ (∑ i ∈ range d, p^i) [MOD m] := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  exact divisor_mersenne_mod_prime hm _ (h ▸ geom_sum_dvd_of_length_dvd p hd)

/-- Unless the base is the prime binary exponent itself, its order
modulo that exponent divides one less than every positive local
length divisor. -/
theorem prime_binary_exponent_order_sub_one {p k m d : ℕ} (hp : p.Prime) (hm : m.Prime)
    (hne : p ≠ m) (hd0 : d ≠ 0) (hd : d ∣ 2*k+1)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    orderOf (p : ZMod m) ∣ d-1 := by
  let _ : Fact m.Prime := ⟨hm⟩
  let x : ZMod m := p
  have hx : x ≠ 0 := by
    intro hz
    apply hne
    exact ((Nat.prime_dvd_prime_iff_eq hm hp).mp ((ZMod.natCast_eq_zero_iff p m).mp hz)).symm
  have hsum := (ZMod.natCast_eq_natCast_iff 1 (∑ i ∈ range d, p^i) m).mpr
    (prime_binary_exponent_subsum_mod hp hm hd h)
  push_cast at hsum
  change 1 = ∑ i ∈ range d, x^i at hsum
  have hg := geom_sum_mul x d
  rw [← hsum, one_mul] at hg
  have hpow : x^d = x := by linear_combination -hg
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have hmul : x^(d-1)*x = 1*x := by
    rw [← pow_succ, show d-1+1 = d by omega, one_mul]
    exact hpow
  exact mul_right_cancel₀ hx hmul

/-- If three divides the local length, the prime binary exponent
must divide p(p+1). -/
theorem prime_binary_exponent_dvd_base_mul_succ {p k m : ℕ} (hp : p.Prime) (hm : m.Prime)
    (hd : 3 ∣ 2*k+1) (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    m ∣ p*(p+1) := by
  have hc := prime_binary_exponent_subsum_mod hp hm hd h
  rw [show (∑ i ∈ range 3, p^i) = p*(p+1)+1 by
    simp [Finset.sum_range_succ]
    ring] at hc
  have hdiv := hc.dvd'
  simpa using hdiv

/-- The length-divisible-by-three case has no prime binary exponent
larger than the base plus one. -/
theorem prime_binary_exponent_le_base_succ {p k m : ℕ} (hp : p.Prime) (hm : m.Prime)
    (hd : 3 ∣ 2*k+1) (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    m ≤ p+1 := by
  rcases hm.dvd_mul.mp (prime_binary_exponent_dvd_base_mul_succ hp hm hd h) with h | h
  · exact (Nat.le_of_dvd hp.pos h).trans (Nat.le_succ _)
  · exact Nat.le_of_dvd (Nat.succ_pos _) h

private theorem order_base_gt_two {p m : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hm : m.Prime) (hlt : p < m) : 2 < orderOf (p : ZMod m) := by
  let _ : Fact m.Prime := ⟨hm⟩
  let x : ZMod m := p
  have hp2 := hp.two_le
  have hmOdd := hm.odd_of_ne_two (by omega)
  have hgap : p+1 < m := by
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨b, hb⟩ := hmOdd
    omega
  have hx0 : x ≠ 0 := by
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt hp.pos hlt) ((ZMod.natCast_eq_zero_iff p m).mp hz)
  have hx1 : x ≠ 1 := by
    intro h
    have hh : (p : ZMod m) = (1 : ℕ) := by simpa using h
    have he := (ZMod.natCast_eq_natCast_iff p 1 m).mp hh
    change p % m = 1 % m at he
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm.one_lt] at he
    omega
  have hxneg : x ≠ -1 := by
    intro h
    have hh : ((p+1 : ℕ) : ZMod m) = 0 := by
      push_cast
      change x+1 = 0
      rw [h, neg_add_cancel]
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < p+1) hgap)
      ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  have ho := ZMod.orderOf_dvd_card_sub_one hx0
  have ho0 : 0 < orderOf x := Nat.pos_of_dvd_of_pos ho (by have := hm.one_lt; omega)
  by_contra! h
  have he : orderOf x = 1 ∨ orderOf x = 2 := by change orderOf x ≤ 2 at h; omega
  rcases he with he | he
  · exact hx1 (orderOf_eq_one_iff.mp he)
  · have hh := pow_orderOf_eq_one x
    rw [he] at hh
    have hz : (x-1)*(x+1) = 0 := by linear_combination hh
    rcases mul_eq_zero.mp hz with hleft | hright
    · exact hx1 (sub_eq_zero.mp hleft)
    · exact hxneg (eq_neg_of_add_eq_zero_left hright)

/-- For a prime binary exponent larger than the odd base, any two
nontrivial divisors of the local length must have a common divisor
greater than two after subtracting one. -/
theorem prime_binary_exponent_gcd_sub_one_gt_two {p k m d e : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hm : m.Prime) (hlt : p < m)
    (hd1 : 1 < d) (he1 : 1 < e) (hd : d ∣ 2*k+1) (he : e ∣ 2*k+1)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    2 < Nat.gcd (d-1) (e-1) := by
  have hdOrder := prime_binary_exponent_order_sub_one hp hm hlt.ne hd1.ne_zero hd h
  have heOrder := prime_binary_exponent_order_sub_one hp hm hlt.ne he1.ne_zero he h
  have hpos := Nat.gcd_pos_of_pos_left (e-1) (by omega : 0 < d-1)
  exact (order_base_gt_two hp hodd hm hlt).trans_le
    (Nat.le_of_dvd hpos (Nat.dvd_gcd hdOrder heOrder))

/-- If the local length is divisible by 35, the binary exponent
cannot be a prime larger than the odd base. -/
theorem no_larger_prime_binary_exponent_of_length_dvd_35 {p k m : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hm : m.Prime) (hlt : p < m)
    (hlen : 35 ∣ 2*k+1) : ArithmeticFunction.sigma 1 (p^(2*k)) ≠ 2^m-1 := by
  intro h
  have hh := prime_binary_exponent_gcd_sub_one_gt_two hp hodd hm hlt
    (by decide : 1 < 5) (by decide : 1 < 7)
    (dvd_trans (by decide : 5 ∣ 35) hlen) (dvd_trans (by decide : 7 ∣ 35) hlen) h
  norm_num at hh

/-- Each power of two below the squared base gives a linear lower
bound for the binary exponent. -/
theorem binary_exponent_gt_mul_of_two_pow_le_base_sq {p k m b : ℕ}
    (hp : p.Prime) (hb : 2^b ≤ p^2)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    b*k < m := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  have hterm : p^(2*k) ≤ ∑ i ∈ range (2*k+1), p^i :=
    Finset.single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))
  have hle : 2^(b*k) ≤ p^(2*k) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hb _
  by_contra! hno
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hno
  have hpos : 0 < 2^m := pow_pos (by decide) _
  omega

/-- An odd prime base forces the binary exponent to exceed three
times the parameter k. -/
theorem binary_exponent_gt_three_mul {p k m : ℕ} (hp : p.Prime) (hodd : Odd p)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    3*k < m := by
  apply binary_exponent_gt_mul_of_two_pow_le_base_sq hp _ h
  have hp2 := hp.two_le
  obtain ⟨j, hj⟩ := hodd
  have hp3 : 3 ≤ p := by omega
  exact (by decide : 2^3 ≤ (3:ℕ)^2).trans (Nat.pow_le_pow_left hp3 _)

/-- The base cannot be one modulo a prime binary exponent. -/
theorem base_mod_prime_binary_exponent_ne_one {p k m : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hk : 0 < k) (hm : m.Prime)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) : p % m ≠ 1 := by
  intro hres
  have hmLarge := binary_exponent_gt_three_mul hp hodd h
  have hlen : 2*k+1 < m := by omega
  have hx : (p : ZMod m) = 1 := by
    have hc : p ≡ 1 [MOD m] := by
      change p % m = 1 % m
      rw [hres, Nat.mod_eq_of_lt hm.one_lt]
    simpa using (ZMod.natCast_eq_natCast_iff p 1 m).mpr hc
  have hd := prime_binary_exponent_subsum_mod hp hm (dvd_refl (2*k+1)) h
  have hc := (ZMod.natCast_eq_natCast_iff 1 (∑ i ∈ range (2*k+1), p^i) m).mpr hd
  push_cast at hc
  have hs : ((1 : ℕ) : ZMod m) = ((2*k+1 : ℕ) : ZMod m) := by
    simpa [hx] using hc
  have he := (ZMod.natCast_eq_natCast_iff 1 (2*k+1) m).mp hs
  change 1 % m = (2*k+1) % m at he
  rw [Nat.mod_eq_of_lt hm.one_lt, Nat.mod_eq_of_lt hlen] at he
  omega

/-- If the base is at most 3k, the length-divisible-by-3 and
length-divisible-by-35 exclusions need no separate size hypothesis
on the prime binary exponent. -/
theorem no_prime_binary_exponent_of_small_base {p k m : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hm : m.Prime)
    (hsmall : p ≤ 3*k) (hlen : 3 ∣ 2*k+1 ∨ 35 ∣ 2*k+1) :
    ArithmeticFunction.sigma 1 (p^(2*k)) ≠ 2^m-1 := by
  intro h
  have hlt := hsmall.trans_lt (binary_exponent_gt_three_mul hp hodd h)
  rcases hlen with hlen | hlen
  · have hupper := prime_binary_exponent_le_base_succ hp hm hlen h
    have hmOdd := hm.odd_of_ne_two (by have := hp.two_le; omega)
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨b, hb⟩ := hmOdd
    omega
  · exact no_larger_prime_binary_exponent_of_length_dvd_35 hp hodd hm hlt hlen h

/-- If q−1 is a power of two, divisibility of an odd geometric sum
by q forces q to divide the length and the base to be one modulo q. -/
theorem divisor_with_pow_two_sub_one {p k q a : ℕ} (hq : q.Prime)
    (ha : q-1 = 2^a) (hd : q ∣ ∑ i ∈ range (2*k+1), p^i) :
    p % q = 1 ∧ q ∣ 2*k+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at hz
  change (∑ i ∈ range (2*k+1), x^i) = 0 at hz
  have hg := geom_sum_mul x (2*k+1)
  rw [hz, zero_mul] at hg
  have hpw := sub_eq_zero.mp hg.symm
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : 2*k+1 ≠ 0)] at hpw
    exact zero_ne_one hpw
  have ho := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ha] at ho
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ho
  have hlen : Odd (2*k+1) := ⟨k, rfl⟩
  have hodd := hlen.of_dvd_nat (orderOf_dvd_iff_pow_eq_one.mpr hpw)
  have hj0 : j = 0 := by
    by_contra hn
    exact hodd.not_two_dvd_nat (hj ▸ dvd_pow_self 2 hn)
  have hx1 : x = 1 := orderOf_eq_one_iff.mp (by simpa [hj0] using hj)
  have hx1' : (p : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa [x] using hx1
  have hm := (ZMod.natCast_eq_natCast_iff p 1 q).mp hx1'
  change p % q = 1 % q at hm
  rw [Nat.mod_eq_of_lt hq.one_lt] at hm
  have hc : ((2*k+1 : ℕ) : ZMod q) = 0 := by simpa [hx1] using hz
  exact ⟨hm, (ZMod.natCast_eq_zero_iff _ _).mp hc⟩

private theorem mersenne_dvd_of_binary_order {q d m : ℕ}
    (hd : d ∣ m) (hpow : (2 : ZMod q)^d = 1) : q ∣ 2^m-1 := by
  obtain ⟨t, rfl⟩ := hd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    pow_mul, hpow, one_pow, sub_self]

/-- An even binary exponent requires p to be one modulo three and
the geometric length to be divisible by three. -/
theorem even_binary_exponent_mod_three {p k m : ℕ} (hp : p.Prime)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) (hm : 2 ∣ m) :
    p % 3 = 1 ∧ 3 ∣ 2*k+1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  apply divisor_with_pow_two_sub_one Nat.prime_three (a := 1) (by decide)
  rw [h]
  exact mersenne_dvd_of_binary_order hm (by decide)

/-- A multiple-of-four binary exponent requires p to be one modulo
five and the geometric length to be divisible by five. -/
theorem four_dvd_binary_exponent_mod_five {p k m : ℕ} (hp : p.Prime)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) (hm : 4 ∣ m) :
    p % 5 = 1 ∧ 5 ∣ 2*k+1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  apply divisor_with_pow_two_sub_one Nat.prime_five (a := 2) (by decide)
  rw [h]
  exact mersenne_dvd_of_binary_order hm (by decide)

/-- A multiple-of-eight binary exponent gives the corresponding
congruences at seventeen. -/
theorem eight_dvd_binary_exponent_mod_seventeen {p k m : ℕ} (hp : p.Prime)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) (hm : 8 ∣ m) :
    p % 17 = 1 ∧ 17 ∣ 2*k+1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  apply divisor_with_pow_two_sub_one (by decide : Nat.Prime 17) (a := 4) (by decide)
  rw [h]
  exact mersenne_dvd_of_binary_order hm (by decide)

/-- Four dividing the binary exponent forces the base to be one
modulo 240 and the geometric length to be divisible by fifteen. -/
theorem four_dvd_binary_exponent_combined {p k m : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) (hm : 4 ∣ m) :
    240 ∣ p-1 ∧ 15 ∣ 2*k+1 := by
  have hm2 := (by decide : 2 ∣ 4).trans hm
  obtain ⟨h3, hlen3⟩ := even_binary_exponent_mod_three hp h hm2
  obtain ⟨h5, hlen5⟩ := four_dvd_binary_exponent_mod_five hp h hm
  have h16 := (even_binary_exponent hp ho hk h (even_iff_two_dvd.mpr hm2)).1
  have hd3 : 3 ∣ p-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hd5 : 5 ∣ p-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hd16 : 16 ∣ p-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hd15 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hd3 hd5
  exact ⟨(by decide : Nat.Coprime 16 15).mul_dvd_of_dvd_of_dvd hd16 hd15,
    (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hlen3 hlen5⟩

/-- Eight dividing the binary exponent forces the base to be one
modulo 4080 and the length to be divisible by 255. -/
theorem eight_dvd_binary_exponent_combined {p k m : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) (hm : 8 ∣ m) :
    4080 ∣ p-1 ∧ 255 ∣ 2*k+1 := by
  obtain ⟨hp240, hlen15⟩ :=
    four_dvd_binary_exponent_combined hp ho hk h ((by decide : 4 ∣ 8).trans hm)
  obtain ⟨hp17, hlen17⟩ := eight_dvd_binary_exponent_mod_seventeen hp h hm
  have hd17 : 17 ∣ p-1 := Nat.dvd_of_mod_eq_zero (by omega)
  exact ⟨(by decide : Nat.Coprime 240 17).mul_dvd_of_dvd_of_dvd hp240 hd17,
    (by decide : Nat.Coprime 15 17).mul_dvd_of_dvd_of_dvd hlen15 hlen17⟩

private theorem geom_sum_valuation_of_mod_one {p q l : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hp : 1 < p) (hl : l ≠ 0) (hres : p % q = 1) :
    padicValNat q (∑ i ∈ range l, p^i) = padicValNat q l := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hd : q ∣ p-1 := by
    refine ⟨p/q, ?_⟩
    have hh := Nat.mod_add_div p q
    rw [hres] at hh
    omega
  have hn : ¬ q ∣ p := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have hlte := padicValNat.pow_sub_pow (hq.odd_of_ne_two hq2) hp hd hn hl
  let S := ∑ i ∈ range l, p^i
  have hgeom : S*(p-1)+1 = p^l := by
    simpa only [show p-1+1 = p by omega] using geom_sum_mul_add (p-1) l
  have hS : S ≠ 0 := by
    have hpow : 1 < p^l := one_lt_pow₀ hp hl
    intro hz
    simp [hz] at hgeom
    omega
  have heq : p^l-1 = S*(p-1) := by omega
  rw [one_pow, heq, padicValNat.mul hS (by omega : p-1 ≠ 0)] at hlte
  change padicValNat q S = _
  omega

/-- At each Fermat prime reached by a power-of-two divisor of the
binary index, the valuation of the geometric length is the
valuation of the index plus the initial Mersenne valuation. -/
theorem fermat_prime_local_length_valuation {p k m q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (ha : q-1 = 2^a)
    (hm0 : m ≠ 0) (hd : 2^b ∣ m) (hinit : q ∣ 2^(2^b)-1)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    padicValNat q (2*k+1) = padicValNat q (2^(2^b)-1) + padicValNat q m := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hqnot2 : ¬ q ∣ 2 := by
    intro hdiv
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdiv)
  obtain ⟨t, ht⟩ := hd
  have ht0 : t ≠ 0 := by intro hz; simp [ht, hz] at hm0
  have hqnotp : ¬ q ∣ 2^(2^b) := fun hdiv => hqnot2 (hq.dvd_of_dvd_pow hdiv)
  have hbase : 1 < (2:ℕ)^(2^b) := one_lt_pow₀ (by decide) (by positivity)
  have hv := padicValNat.pow_sub_pow (hq.odd_of_ne_two hq2) hbase hinit hqnotp ht0
  rw [one_pow, ← pow_mul, ← ht] at hv
  have hqM : q ∣ 2^m-1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hinit
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at hz
    exact mersenne_dvd_of_binary_order ⟨t, ht⟩ hz
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  have hres := (divisor_with_pow_two_sub_one hq ha (h ▸ hqM)).1
  have hgeom := geom_sum_valuation_of_mod_one hq hq2 hp.one_lt (by omega : 2*k+1 ≠ 0) hres
  rw [h, hv] at hgeom
  have hvm : padicValNat q m = padicValNat q t := by
    rw [ht, padicValNat.mul (by positivity : 2^b ≠ 0) ht0,
      padicValNat.eq_zero_of_not_dvd (fun hdiv => hqnot2 (hq.dvd_of_dvd_pow hdiv)), zero_add]
  rw [hvm]
  exact hgeom.symm

private theorem valuation_eq_one_of_dvd_not_sq {q n : ℕ} (hq : q.Prime)
    (hn : n ≠ 0) (hd : q ∣ n) (hnd : ¬ q^2 ∣ n) : padicValNat q n = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hlo := (padicValNat_dvd_iff_le (p := q) (n := 1) hn).mp (by simpa using hd)
  have hhi := mt (padicValNat_dvd_iff_le (p := q) (n := 2) hn).mpr hnd
  omega

/-- Exact valuation at three when the binary exponent is even. -/
theorem even_binary_exponent_three_valuation {p k m : ℕ} (hp : p.Prime)
    (hm0 : m ≠ 0) (hm : 2 ∣ m)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    padicValNat 3 (2*k+1) = 1 + padicValNat 3 m := by
  have hv := fermat_prime_local_length_valuation (a := 1) (b := 1)
    hp Nat.prime_three (by decide) (by decide) hm0 hm (by decide) h
  have hc : padicValNat 3 (2^(2^1)-1) = 1 :=
    valuation_eq_one_of_dvd_not_sq Nat.prime_three (by decide) (by decide) (by decide)
  rwa [hc] at hv

/-- Exact valuation at five when four divides the binary exponent. -/
theorem four_dvd_binary_exponent_five_valuation {p k m : ℕ} (hp : p.Prime)
    (hm0 : m ≠ 0) (hm : 4 ∣ m)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    padicValNat 5 (2*k+1) = 1 + padicValNat 5 m := by
  have hv := fermat_prime_local_length_valuation (a := 2) (b := 2)
    hp Nat.prime_five (by decide) (by decide) hm0 hm (by decide) h
  have hc : padicValNat 5 (2^(2^2)-1) = 1 :=
    valuation_eq_one_of_dvd_not_sq Nat.prime_five (by decide) (by decide) (by decide)
  rwa [hc] at hv

/-- Exact valuation at seventeen when eight divides the binary exponent. -/
theorem eight_dvd_binary_exponent_seventeen_valuation {p k m : ℕ} (hp : p.Prime)
    (hm0 : m ≠ 0) (hm : 8 ∣ m)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    padicValNat 17 (2*k+1) = 1 + padicValNat 17 m := by
  have hv := fermat_prime_local_length_valuation (a := 4) (b := 3)
    hp (by decide : Nat.Prime 17) (by decide) (by decide) hm0 hm (by decide) h
  have hc : padicValNat 17 (2^(2^3)-1) = 1 :=
    valuation_eq_one_of_dvd_not_sq (by decide) (by decide) (by decide) (by decide)
  rwa [hc] at hv

/-- For a solution, a Fermat-prime modulus detects divisibility of the
binary index by the order of two at that modulus. -/
theorem binary_order_dvd_iff_local_fermat {p k m q a : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha : q-1 = 2^a)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    orderOf (2 : ZMod q) ∣ m ↔ p % q = 1 ∧ q ∣ 2*k+1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  constructor
  · intro hm
    have hd := mersenne_dvd_of_binary_order hm (pow_orderOf_eq_one (2 : ZMod q))
    exact divisor_with_pow_two_sub_one hq ha (h ▸ hd)
  · rintro ⟨hres, hlen⟩
    have hx : (p : ZMod q) = 1 := by
      have hh : p ≡ 1 [MOD q] := by
        change p % q = 1 % q
        rw [hres, Nat.mod_eq_of_lt hq.one_lt]
      simpa using (ZMod.natCast_eq_natCast_iff p 1 q).mpr hh
    have hz : ((2*k+1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hlen
    have hd : q ∣ ∑ i ∈ range (2*k+1), p^i := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      simpa [hx] using hz
    rw [h] at hd
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      sub_eq_zero] at hzero
    exact orderOf_dvd_iff_pow_eq_one.mpr hzero

private theorem two_order_of_pow {q n : ℕ} (hnot : (2 : ZMod q)^(2^n) ≠ 1)
    (hfin : (2 : ZMod q)^(2^(n+1)) = 1) : orderOf (2 : ZMod q) = 2^(n+1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow hnot hfin

/-- The local residue at three detects even binary indices exactly. -/
theorem two_dvd_binary_exponent_iff {p k m : ℕ} (hp : p.Prime)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    2 ∣ m ↔ p % 3 = 1 ∧ 3 ∣ 2*k+1 := by
  have ho : orderOf (2 : ZMod 3) = 2 :=
    two_order_of_pow (q := 3) (n := 0) (by decide) (by decide)
  simpa only [ho] using binary_order_dvd_iff_local_fermat (a := 1) hp Nat.prime_three (by decide) h

/-- The local residue at five detects binary indices divisible by four. -/
theorem four_dvd_binary_exponent_iff {p k m : ℕ} (hp : p.Prime)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    4 ∣ m ↔ p % 5 = 1 ∧ 5 ∣ 2*k+1 := by
  have ho : orderOf (2 : ZMod 5) = 4 :=
    two_order_of_pow (q := 5) (n := 1) (by decide) (by decide)
  simpa only [ho] using binary_order_dvd_iff_local_fermat (a := 2) hp Nat.prime_five (by decide) h

/-- The local residue at seventeen detects binary indices divisible by eight. -/
theorem eight_dvd_binary_exponent_iff {p k m : ℕ} (hp : p.Prime)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    8 ∣ m ↔ p % 17 = 1 ∧ 17 ∣ 2*k+1 := by
  have ho : orderOf (2 : ZMod 17) = 8 :=
    two_order_of_pow (q := 17) (n := 2) (by decide) (by decide)
  simpa only [ho] using binary_order_dvd_iff_local_fermat (q := 17) (a := 4) hp (by decide) (by decide) h

/-- The local residue at 257 detects binary indices divisible by sixteen. -/
theorem sixteen_dvd_binary_exponent_iff {p k m : ℕ} (hp : p.Prime)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    16 ∣ m ↔ p % 257 = 1 ∧ 257 ∣ 2*k+1 := by
  have ho : orderOf (2 : ZMod 257) = 16 :=
    two_order_of_pow (q := 257) (n := 3) (by decide) (by decide)
  simpa only [ho] using binary_order_dvd_iff_local_fermat (q := 257) (a := 8) hp (by norm_num) (by decide) h

/-- The local residue at 65537 detects binary indices divisible by 32. -/
theorem thirty_two_dvd_binary_exponent_iff {p k m : ℕ} (hp : p.Prime)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) :
    32 ∣ m ↔ p % 65537 = 1 ∧ 65537 ∣ 2*k+1 := by
  have ho : orderOf (2 : ZMod 65537) = 32 :=
    two_order_of_pow (q := 65537) (n := 4) (by decide) (by decide)
  simpa only [ho] using binary_order_dvd_iff_local_fermat (q := 65537) (a := 16) hp (by norm_num) (by decide) h

private theorem dvd_sub_one_of_mod_one {p q : ℕ} (h : p % q = 1) : q ∣ p-1 := by
  refine ⟨p/q, ?_⟩
  have hh := Nat.mod_add_div p q
  rw [h] at hh
  omega

/-- A binary index divisible by 32 requires all five listed Fermat
primes in the geometric length and in the base minus one. -/
theorem thirty_two_dvd_binary_exponent_combined {p k m : ℕ} (hp : p.Prime)
    (ho : Odd p) (hk : 0 < k)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) (hm : 32 ∣ m) :
    68719476720 ∣ p-1 ∧ 4294967295 ∣ 2*k+1 := by
  obtain ⟨hp0, hk0⟩ :=
    eight_dvd_binary_exponent_combined hp ho hk h ((by decide : 8 ∣ 32).trans hm)
  obtain ⟨hp257, hk257⟩ := (sixteen_dvd_binary_exponent_iff hp h).mp
    ((by decide : 16 ∣ 32).trans hm)
  obtain ⟨hp65537, hk65537⟩ := (thirty_two_dvd_binary_exponent_iff hp h).mp hm
  have hd257 := dvd_sub_one_of_mod_one hp257
  have hd65537 := dvd_sub_one_of_mod_one hp65537
  have hp1 := (by norm_num [Nat.Coprime] : Nat.Coprime 4080 257).mul_dvd_of_dvd_of_dvd hp0 hd257
  have hk1 := (by norm_num [Nat.Coprime] : Nat.Coprime 255 257).mul_dvd_of_dvd_of_dvd hk0 hk257
  have hcp : Nat.Coprime (4080*257) 65537 := by norm_num [Nat.Coprime]
  have hck : Nat.Coprime (255*257) 65537 := by norm_num [Nat.Coprime]
  constructor
  · have hh := hcp.mul_dvd_of_dvd_of_dvd hp1 hd65537
    norm_num at hh
    exact hh
  · have hh := hck.mul_dvd_of_dvd_of_dvd hk1 hk65537
    norm_num at hh
    exact hh

/-- For an index divisible by 32, the Fermat-prime product gives
an explicit lower bound on the index from the largest summand. -/
theorem binary_exponent_gt_of_thirty_two_dvd {p k m : ℕ} (hp : p.Prime)
    (ho : Odd p) (hk : 0 < k)
    (h : ArithmeticFunction.sigma 1 (p^(2*k)) = 2^m-1) (hm : 32 ∣ m) :
    (2:ℕ)^37 < m := by
  obtain ⟨hpdiv, hkdiv⟩ := thirty_two_dvd_binary_exponent_combined hp ho hk h hm
  have hpBound := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hpdiv
  have hpLarge : (2:ℕ)^35 ≤ p := by
    calc
      _ ≤ 68719476720 := by norm_num
      _ ≤ p-1 := hpBound
      _ ≤ p := Nat.sub_le _ _
  have hkBound := Nat.le_of_dvd (Nat.succ_pos (2*k)) hkdiv
  have hkmul : 2*((2:ℕ)^31-1)+1 ≤ 2*k+1 := by
    rw [show 2*((2:ℕ)^31-1)+1 = 4294967295 by norm_num]
    exact hkBound
  have hkLarge : (2:ℕ)^31-1 ≤ k :=
    Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hkmul) (by decide)
  have hpow : 2^(35*2) ≤ p^2 := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hpLarge _
  have hmLarge := binary_exponent_gt_mul_of_two_pow_le_base_sq hp hpow h
  calc
    (2:ℕ)^37 ≤ (35*2)*((2:ℕ)^31-1) := by norm_num
    _ ≤ (35*2)*k := Nat.mul_le_mul_left _ hkLarge
    _ < m := hmLarge

/-- No positive odd-prime-base solution has binary index a power
of two with exponent at most 37. -/
theorem no_dyadic_binary_exponent_through_37 {p k t : ℕ} (hp : p.Prime)
    (ho : Odd p) (hk : 0 < k) (ht : t ≤ 37) :
    ArithmeticFunction.sigma 1 (p^(2*k)) ≠ 2^(2^t)-1 := by
  intro h
  have hm := (necessary_congruences hp ho hk h).1
  by_cases ht5 : 5 ≤ t
  · have hd : 32 ∣ 2^t := pow_dvd_pow 2 ht5
    have hg := binary_exponent_gt_of_thirty_two_dvd hp ho hk h hd
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht)) hg
  · have ht2 : 2 ≤ t := by
      by_contra! hsmall
      have hsmall' : t ≤ 1 := by omega
      have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hsmall'
      norm_num at hh
      omega
    have hd : 4 ∣ 2^t := pow_dvd_pow 2 ht2
    have ht4 : t ≤ 4 := by omega
    have hupper : 2^t ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht4
    have hlen := (four_dvd_binary_exponent_combined hp ho hk h hd).2
    have hkb := Nat.le_of_dvd (by omega : 0 < 2*k+1) hlen
    have hlower := binary_exponent_gt_three_mul hp ho h
    omega

#print axioms necessary_congruences
#print axioms order_divides_exponent_minus_one
#print axioms even_binary_exponent
#print axioms prime_binary_exponent_order_sub_one
#print axioms prime_binary_exponent_le_base_succ
#print axioms no_larger_prime_binary_exponent_of_length_dvd_35
#print axioms base_mod_prime_binary_exponent_ne_one
#print axioms no_prime_binary_exponent_of_small_base
#print axioms four_dvd_binary_exponent_combined
#print axioms eight_dvd_binary_exponent_combined
#print axioms even_binary_exponent_three_valuation
#print axioms four_dvd_binary_exponent_five_valuation
#print axioms eight_dvd_binary_exponent_seventeen_valuation
#print axioms thirty_two_dvd_binary_exponent_combined
#print axioms no_dyadic_binary_exponent_through_37

end A202274
