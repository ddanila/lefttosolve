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

#print axioms necessary_congruences
#print axioms order_divides_exponent_minus_one
#print axioms even_binary_exponent

end A202274
