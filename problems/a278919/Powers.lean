import OMAStatements.S_oeis_a278919
import Mathlib

/-! Classify the solutions of A278919 for which k-1 is a power of two. -/
namespace PowerSolutions
open OMA.S_oeis_a278919

private theorem sum_two (e : ℕ) : sigma (2^e) + 1 = 2^(e+1) := by
  unfold sigma
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  change (∑ i ∈ Finset.range (e+1), (2:ℕ)^i) + 1 = _
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ _ (e+1), pow_succ 2 (e+1)]
    omega

theorem exponent_dvd (p e : ℕ) (hp : 1 < p) (he : 0 < e) : e ∣ (p^e-1).totient := by
  let m := p^e-1
  let t := m.totient
  have hpos : 0 < p := by omega
  have hc : Nat.Coprime p m := by
    apply Nat.Coprime.of_dvd_left (dvd_pow_self p he.ne')
    exact (Nat.coprime_self_sub_right (pow_pos hpos e)).mpr (Nat.coprime_one_right _)
  have base : 1 ≡ p^e [MOD m] :=
    (Nat.modEq_iff_dvd' (show 0 < (p:ℕ)^e by have := hp; positivity : 1 ≤ (p:ℕ)^e)).mpr (dvd_refl _)
  have rem : 1 ≡ p^(t%e) [MOD m] := by
    have h := (base.pow (t/e)).mul_right (p^(t%e))
    rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
    exact ((Nat.ModEq.pow_totient hc).symm).trans h.symm
  apply Nat.dvd_of_mod_eq_zero
  change t % e = 0
  by_contra hn
  have lt := Nat.pow_lt_pow_right hp (Nat.mod_lt t he)
  have gt := one_lt_pow₀ hp hn
  exact (Nat.not_le_of_lt (by unfold m; omega : p^(t%e)-1 < m))
    (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' gt.le).mp rem))

private theorem small (e : ℕ) (he : 0 < e) (hd : (2^e-1).totient ∣ 2^(e+1)) :
    ∃ i ≤ 5, e = 2^i := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((exponent_dvd 2 e (by decide) he).trans hd)
  refine ⟨i,?_,rfl⟩
  by_contra! hi
  have hm : 641 ∣ 2^(2^i)-1 := (by decide : 641 ∣ 2^64-1).trans
    (Nat.pow_sub_one_dvd_pow_sub_one 2 (pow_dvd_pow 2 (show 6 ≤ i by omega)))
  have ht := (Nat.totient_dvd_of_dvd hm).trans hd
  rw [Nat.totient_prime (by norm_num : Nat.Prime 641)] at ht
  have h5 := (by decide : 5 ∣ 641-1).trans ht
  exact (by decide : ¬ 5 ∣ 2) ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5)

private theorem admissible (i : ℕ) (hi : i ≤ 5) :
    (2^(2^i)-1).totient = 2^(2^i-1) := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    have h : i ≤ 4 := by omega
    have prime : Nat.Prime (2^(2^i)+1) := by interval_cases i <;> norm_num
    have co : Nat.Coprime (2^(2^i)-1) (2^(2^i)+1) := by interval_cases i <;> decide
    have hp : 0 < (2:ℕ)^(2^i) := by positivity
    have ha : 0 < (2:ℕ)^i := by positivity
    have split : 2^(2^(i+1))-1 = (2^(2^i)-1)*(2^(2^i)+1) := by
      rw [pow_succ 2 i, pow_mul, sq, Nat.sub_mul, Nat.mul_add, mul_one, one_mul,
        ← Nat.sub_sub, Nat.add_sub_cancel]
    rw [split, Nat.totient_mul co, Nat.totient_prime prime, Nat.add_sub_cancel, ih (by omega),
      ← pow_add, pow_succ 2 i]
    congr 1
    omega

theorem classify (e : ℕ) : 2^e+1 ∈ S ↔ ∃ i ≤ 5, e = 2^i := by
  change 3 ≤ 2^e+1 ∧ (2^e+1-2).totient ∣ sigma (2^e+1-1) + 1 ↔ _
  rw [Nat.add_sub_cancel, sum_two, show 2^e+1-2 = 2^e-1 by omega]
  constructor
  · rintro ⟨hl,hd⟩
    exact small e (by by_contra! h; simp [show e = 0 by omega] at hl) hd
  · rintro ⟨i,hi,rfl⟩
    have h := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show (2:ℕ)^i ≠ 0 by positivity)
    rw [admissible i hi]
    exact ⟨by omega, pow_dvd_pow 2 ((Nat.sub_le _ _).trans (Nat.le_succ _))⟩

#print axioms classify
end PowerSolutions
