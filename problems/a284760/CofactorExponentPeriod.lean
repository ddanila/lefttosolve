import PrimePowerMomentEvaluator
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

namespace OMA.A284760

open Finset

private theorem cofactorPrimePowerCheck_eq_of_congruences (c n m : ℕ)
    (hc : c ≠ 0) (hn : 7 ≤ n) (hm : 7 ≤ m)
    (hmod : ∀ q ∈ c.primeFactors, n ≡ m [MOD (q ^ (2 * c.factorization q)).totient]) :
    cofactorPrimePowerCheck c n = cofactorPrimePowerCheck c m := by
  rw [Bool.eq_iff_iff]
  simp only [cofactorPrimePowerCheck_eq_true_iff]
  apply forall_congr'
  intro q
  refine ⟨fun h hq => ?_, fun h hq => ?_⟩ <;> specialize h hq
  all_goals
    obtain ⟨hprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hv : 0 < c.factorization q := hprime.factorization_pos_of_dvd hc hqd
    have hper : q - 1 ∣ (q ^ (2 * c.factorization q)).totient := by
      conv_rhs => rw [show 2 * c.factorization q = (2 * c.factorization q - 1) + 1 by omega,
        Nat.totient_prime_pow_succ hprime]
      exact dvd_mul_left _ _
    have h3 := (hmod q hq).sub (by omega : 3 ≤ n) (by omega : 3 ≤ m) (Nat.ModEq.refl 3)
    have h5 := (hmod q hq).sub (by omega : 5 ≤ n) (by omega : 5 ≤ m) (Nat.ModEq.refl 5)
    have hclass (i j : ℕ) (hij : i ≡ j [MOD q - 1]) : (q - 1 ∣ i) ↔ q - 1 ∣ j := by
      simp only [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h => hij.symm.trans h, fun h => hij.trans h⟩
  · rw [← h3, ← hclass _ _ (h3.of_dvd hper), ← hclass _ _ (h5.of_dvd hper)]
    exact h
  · rw [h3, hclass _ _ (h3.of_dvd hper), hclass _ _ (h5.of_dvd hper)]
    exact h

private theorem coprime_alignedCofactorModulus_of_lt_prime (c p : ℕ)
    (hc : c ≠ 0) (hp : p.Prime) (hcp : c < p) :
    p.Coprime (alignedCofactorModulus c) := by
  unfold alignedCofactorModulus
  apply Nat.Coprime.of_dvd_right (c.primeFactors.lcm_dvd_prod _)
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqlt : q < p := (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hqd).trans_lt hcp
  have hqp : p.Coprime q := (Nat.coprime_primes hp hqprime).mpr (by omega)
  have hqpred : p.Coprime (q - 1) := hp.coprime_iff_not_dvd.mpr fun h =>
    (not_le_of_gt (by omega : q - 1 < p)) (Nat.le_of_dvd (by have := hqprime.two_le; omega) h)
  exact ((hqp.pow_right _).mul_right hqpred).coprime_dvd_right
    (Nat.div_dvd_of_dvd ((Nat.gcd_dvd_left (q - 1) c).trans (dvd_mul_left _ _)))

private theorem cofactorPrimePowerCheck_eq_mod_of_pow_eq_one (c p a period : ℕ)
    (hc : 7 ≤ c) (hp : 0 < p) (hperiod : p ^ period ≡ 1 [MOD alignedCofactorModulus c]) :
    cofactorPrimePowerCheck c (c * p ^ a) = cofactorPrimePowerCheck c (c * p ^ (a % period)) := by
  let M := alignedCofactorModulus c
  let r := a % period
  let k := a / period
  have ha : r + period * k = a := Nat.mod_add_div a period
  have hpow : p ^ (period * k) ≡ 1 [MOD M] := by
    rw [pow_mul]
    simpa only [one_pow] using hperiod.pow k
  have hal := (aligned_cofactor_iff c (p ^ (period * k)) (by omega)
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne'))).mpr
      (Nat.modEq_zero_iff_dvd.mp (hpow.sub (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne'))
        le_rfl (Nat.ModEq.refl 1)))
  change cofactorPrimePowerCheck c (c * p ^ a) = cofactorPrimePowerCheck c (c * p ^ r)
  apply cofactorPrimePowerCheck_eq_of_congruences c _ _ (by omega)
    (hc.trans (Nat.le_mul_of_pos_right _ (pow_pos hp _)))
    (hc.trans (Nat.le_mul_of_pos_right _ (pow_pos hp _)))
  intro q hq
  obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hh := (hal q hqprime hqd).mul_right (p ^ r)
  simpa only [mul_assoc, ← pow_add, Nat.add_comm (period * k) r, ha] using hh

private theorem cofactorPrimePowerCheck_eq_mod_period (c p a : ℕ)
    (hc : 7 ≤ c) (hp : p.Prime) (hcp : c < p) :
    let period := (alignedCofactorModulus c).totient
    cofactorPrimePowerCheck c (c * p ^ a) = cofactorPrimePowerCheck c (c * p ^ (a % period)) :=
  cofactorPrimePowerCheck_eq_mod_of_pow_eq_one c p a _ hc hp.pos
    (Nat.ModEq.pow_totient (coprime_alignedCofactorModulus_of_lt_prime c p (by omega) hp hcp))

/-- For a fixed odd cofactor c below p, all local tests at the primes
in c can screen the exponent in one finite period. -/
theorem cofactorPrimePowerCheck_reduced_exponent_of_quartic_zero
    (transfer : BernoulliTotientTransfer) (c p a : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hcp : c < p)
    (hz : (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2)) :
    let period := (alignedCofactorModulus c).totient
    cofactorPrimePowerCheck c (c * p ^ (a % period)) = true := by
  let n := c * p ^ a
  have hn : 7 ≤ n := hc7.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have ho : Odd n := hc.mul ((hp.odd_of_ne_two (by omega)).pow)
  have hfull := (quarticPrimePowerCheck_eq_true_iff transfer n hn ho).mpr hz
  change cofactorPrimePowerCheck c (c * p ^ (a % (alignedCofactorModulus c).totient)) = true
  rw [← cofactorPrimePowerCheck_eq_mod_period c p a hc7 hp hcp]
  simp only [quarticPrimePowerCheck, cofactorPrimePowerCheck_eq_true_iff] at hfull ⊢
  intro q hq
  obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqlt : q < p := (Nat.le_of_dvd (by omega : 0 < c) hqd).trans_lt hcp
  have hnfac : n.factorization q = c.factorization q := by
    have hcop : c.Coprime p := (hp.coprime_iff_not_dvd.mpr fun h =>
      (not_le_of_gt hcp) (Nat.le_of_dvd (by omega) h)).symm
    have hqnot : ¬ q ∣ p ^ a := fun h =>
      (ne_of_lt hqlt) ((Nat.prime_dvd_prime_iff_eq hqprime hp).mp (hqprime.dvd_of_dvd_pow h))
    rw [Nat.factorization_mul_apply_of_coprime (hcop.pow_right _),
      Nat.factorization_eq_zero_of_not_dvd hqnot, add_zero]
  have hnq := hfull q (Nat.mem_primeFactors.mpr ⟨hqprime, dvd_mul_of_dvd_left hqd _, by omega⟩)
  let check (b : ℕ) : Prop :=
    7 ≤ q ∧ (¬ q - 1 ∣ n - 3) ∧ (¬ q - 1 ∣ n - 5) ∧
      primePowerMoment q b (3 * b) ((n - 3) % (q ^ (2 * b)).totient) = 0
  exact (congrArg check hnfac).mp hnq

/-- Use a common modulus for the local exponents in c. This computes
the cofactor test without constructing the full power p^a. -/
def cofactorLocalModulus (c : ℕ) : ℕ :=
  c.primeFactors.lcm fun q => primePowerTotient q (2 * c.factorization q)

private theorem cofactorLocalFactor_ne_zero {c q : ℕ} (hq : q ∈ c.primeFactors) :
    primePowerTotient q (2 * c.factorization q) ≠ 0 := by
  have hprime := (Nat.mem_primeFactors.mp hq).1
  rw [primePowerTotient_eq _ _ hprime]
  exact (Nat.totient_pos.mpr (pow_pos hprime.pos _)).ne'

private theorem cofactorLocalModulus_ne_zero (c : ℕ) : cofactorLocalModulus c ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr fun _ hq => cofactorLocalFactor_ne_zero hq

/-- For a prime outside the cofactor, the nonunit part comes only
from the predecessor of a prime dividing the cofactor. -/
theorem cofactorLocalModulus_factorization (c p : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ c) :
    (cofactorLocalModulus c).factorization p =
      c.primeFactors.sup fun q => (q - 1).factorization p := by
  rw [cofactorLocalModulus, Finset.factorization_lcm (fun _ hq => cofactorLocalFactor_ne_zero hq)]
  apply Finset.sup_congr rfl
  intro q hq
  obtain ⟨hqprime, hqd, hc⟩ := Nat.mem_primeFactors.mp hq
  have hv := hqprime.factorization_pos_of_dvd hc hqd
  have hqnot : ¬ p ∣ q := fun h =>
    hpc (((Nat.prime_dvd_prime_iff_eq hp hqprime).mp h).symm ▸ hqd)
  have he : 2 * c.factorization q = (2 * c.factorization q - 1) + 1 := by omega
  rw [primePowerTotient_eq _ _ hqprime, he, Nat.totient_prime_pow_succ hqprime,
    Nat.factorization_mul (pow_ne_zero _ hqprime.ne_zero) (Nat.sub_ne_zero_of_lt hqprime.one_lt)]
  simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hqnot]

def cofactorExponentCheck (c p a : ℕ) : Bool :=
  let M := cofactorLocalModulus c
  let r := (npowBinRec a (p : ZMod M)).val
  cofactorPrimePowerCheck c (c * r + 7 * M)

theorem cofactorExponentCheck_eq (c p a : ℕ) (hc : 7 ≤ c) (hp : 0 < p) :
    cofactorExponentCheck c p a = cofactorPrimePowerCheck c (c * p ^ a) := by
  let M := cofactorLocalModulus c
  let r := (npowBinRec a (p : ZMod M)).val
  have hM : M ≠ 0 := cofactorLocalModulus_ne_zero c
  let : NeZero M := ⟨hM⟩
  have hr : r ≡ p ^ a [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [show (r : ZMod M) = npowBinRec a (p : ZMod M) from ZMod.natCast_zmod_val _,
      npowBinRec_eq_pow, Nat.cast_pow]
  have hmul := hr.mul_left c
  have hzero : 7 * M ≡ 0 [MOD M] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hall : c * r + 7 * M ≡ c * p ^ a [MOD M] := by
    simpa only [add_zero] using hmul.add hzero
  change cofactorPrimePowerCheck c (c * r + 7 * M) = cofactorPrimePowerCheck c (c * p ^ a)
  apply cofactorPrimePowerCheck_eq_of_congruences c _ _ (by omega) (by omega)
    (hc.trans (Nat.le_mul_of_pos_right _ (pow_pos hp _)))
  intro q hq
  have hd : (q ^ (2 * c.factorization q)).totient ∣ M :=
    (primePowerTotient_eq _ _ (Nat.mem_primeFactors.mp hq).1) ▸
      Finset.dvd_lcm (f := fun s => primePowerTotient s (2 * c.factorization s)) hq
  exact hall.of_dvd hd

theorem power_modEq_of_repeated_power (M p start period a : ℕ)
    (hstart : start ≤ a)
    (hcycle : p ^ (start + period) ≡ p ^ start [MOD M]) :
    p ^ a ≡ p ^ (start + (a - start) % period) [MOD M] := by
  let r := (a - start) % period
  let k := (a - start) / period
  have ha : start + (r + period * k) = a := by
    rw [Nat.mod_add_div]
    exact Nat.add_sub_of_le hstart
  have hk (j : ℕ) : p ^ (start + period * j) ≡ p ^ start [MOD M] := by
    induction j with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using Nat.ModEq.refl (p ^ start)
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
      exact (ih.mul_right (p ^ period)).trans (by simpa only [pow_add] using hcycle)
  have hh := (hk k).mul_right (p ^ r)
  rw [← pow_add, ← pow_add, Nat.add_assoc, Nat.add_comm (period * k) r, ha] at hh
  exact hh
/-- A repeated power residue bounds the cofactor test to a finite prefix
and one cycle, even if p is not coprime to the local modulus. -/
theorem cofactorExponentCheck_eq_of_repeated_power (c p start period a : ℕ)
    (hstart : start ≤ a)
    (hcycle : p ^ (start + period) ≡ p ^ start [MOD cofactorLocalModulus c]) :
    cofactorExponentCheck c p a = cofactorExponentCheck c p (start + (a - start) % period) := by
  have he := power_modEq_of_repeated_power _ p start period a hstart hcycle
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  rw [Nat.cast_pow, Nat.cast_pow] at hm
  simp only [cofactorExponentCheck, npowBinRec_eq_pow]
  rw [hm]

/-- The alignment modulus captures precisely the congruences after
multiplication by the cofactor at every prime in that cofactor. -/
theorem cofactor_inputs_congruent_iff (c x y : ℕ) (hc : c ≠ 0) :
    (∀ q : ℕ, q.Prime → q ∣ c →
      c * x ≡ c * y [MOD (q ^ (2 * c.factorization q)).totient]) ↔
      x ≡ y [MOD alignedCofactorModulus c] := by
  wlog hle : x ≤ y generalizing x y
  · have hswap := this y x (by omega)
    exact ⟨fun h => (hswap.mp fun q hq hqd => (h q hq hqd).symm).symm,
      fun h q hq hqd => (hswap.mpr h.symm q hq hqd).symm⟩
  let s := y - x + 1
  have hs : x + s = y + 1 := by omega
  have hshift (m : ℕ) : c * x ≡ c * y [MOD m] ↔ c * s ≡ c [MOD m] := by
    constructor
    · intro h
      apply Nat.ModEq.add_left_cancel' (c * x)
      rw [← Nat.mul_add, hs, Nat.mul_add, mul_one]
      exact h.symm.add_right c
    · intro h
      have hh := h.add_left (c * x)
      rw [← Nat.mul_add, hs, Nat.mul_add, mul_one] at hh
      exact (Nat.ModEq.add_right_cancel' c hh).symm
  simp only [hshift]
  rw [aligned_cofactor_iff c s hc (by omega), Nat.modEq_iff_dvd' hle]
  simp [s]

/-- A congruence that preserves the local tests of c also
preserves alignment of every divisor of c. -/
theorem cofactor_aligned_divisor_iff_of_modEq_aligned_powers (c p a e d : ℕ)
    (hc : c ≠ 0) (hd : d ∣ c)
    (hmod : p ^ a ≡ p ^ e [MOD alignedCofactorModulus c]) :
    (∀ q : ℕ, q.Prime → q ∣ d →
      c * p ^ a ≡ d [MOD (q ^ (2 * d.factorization q)).totient]) ↔
    (∀ q : ℕ, q.Prime → q ∣ d →
      c * p ^ e ≡ d [MOD (q ^ (2 * d.factorization q)).totient]) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hd
    exact hc (by simpa using hk)
  have hfac := (Nat.factorization_le_iff_dvd hd0 hc).mpr hd
  have he (q : ℕ) (hq : q.Prime) (hqd : q ∣ d) :
      c * p ^ a ≡ c * p ^ e [MOD (q ^ (2 * d.factorization q)).totient] := by
    have hle : d.factorization q ≤ c.factorization q := hfac q
    exact ((cofactor_inputs_congruent_iff c _ _ hc).mpr hmod q hq (hqd.trans hd)).of_dvd
      (Nat.totient_dvd_of_dvd (pow_dvd_pow q (by omega)))
  exact ⟨fun h q hq hqd => (he q hq hqd).symm.trans (h q hq hqd),
    fun h q hq hqd => (he q hq hqd).trans (h q hq hqd)⟩

/-- Test the nontrivial divisors of c for alignment without
constructing the full power p^a. -/
def cofactorHasAlignedDivisor (c p a : ℕ) : Bool :=
  (List.range (c + 1)).any fun d =>
    let M := alignedCofactorModulus d
    decide (1 < d ∧ d ∣ c) && decide ((c / d : ℕ) * npowBinRec a (p : ZMod M) = 1)

theorem cofactorHasAlignedDivisor_eq_true_iff (c p a : ℕ) (hc : c ≠ 0) (hp : 0 < p) :
    cofactorHasAlignedDivisor c p a = true ↔
      ∃ d : ℕ, 1 < d ∧ d ∣ c ∧
        ∀ q : ℕ, q.Prime → q ∣ d → c * p ^ a ≡ d [MOD (q ^ (2 * d.factorization q)).totient] := by
  unfold cofactorHasAlignedDivisor
  rw [List.any_eq_true]
  have hcheck (d : ℕ) (hd : 1 < d) (hdc : d ∣ c) :
      ((c / d : ℕ) * npowBinRec a (p : ZMod (alignedCofactorModulus d)) = 1) ↔
        ∀ q : ℕ, q.Prime → q ∣ d →
          c * p ^ a ≡ d [MOD (q ^ (2 * d.factorization q)).totient] := by
    let s := (c / d) * p ^ a
    have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (Nat.div_pos (Nat.le_of_dvd hcpos hdc) (by omega)).ne' (pow_ne_zero _ hp.ne'))
    have hds : d * s = c * p ^ a := by
      rw [show d * s = (c / d * d) * p ^ a by dsimp [s]; ac_rfl,
        Nat.div_mul_cancel hdc]
    rw [npowBinRec_eq_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff]
    change s ≡ 1 [MOD alignedCofactorModulus d] ↔ _
    rw [← hds, aligned_cofactor_iff d s (by omega) hs]
    exact ⟨fun h => (Nat.modEq_iff_dvd' hs).mp h.symm,
      fun h => ((Nat.modEq_iff_dvd' hs).mpr h).symm⟩
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨d, _, ⟨hd, hdc⟩, h⟩
    exact ⟨d, hd, hdc, (hcheck d hd hdc).mp h⟩
  · rintro ⟨d, hd, hdc, h⟩
    exact ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hdc),
      ⟨hd, hdc⟩, (hcheck d hd hdc).mpr h⟩

theorem cofactorHasAlignedDivisor_eq_of_modEq_aligned_powers (c p a e : ℕ)
    (hc : c ≠ 0) (hp : 0 < p)
    (hmod : p ^ a ≡ p ^ e [MOD alignedCofactorModulus c]) :
    cofactorHasAlignedDivisor c p a = cofactorHasAlignedDivisor c p e := by
  rw [Bool.eq_iff_iff, cofactorHasAlignedDivisor_eq_true_iff c p a hc hp,
    cofactorHasAlignedDivisor_eq_true_iff c p e hc hp]
  constructor <;> rintro ⟨d, hd, hdc, h⟩
  · exact ⟨d, hd, hdc, (cofactor_aligned_divisor_iff_of_modEq_aligned_powers c p a e d
      hc hdc hmod).mp h⟩
  · exact ⟨d, hd, hdc, (cofactor_aligned_divisor_iff_of_modEq_aligned_powers c p a e d
      hc hdc hmod).mpr h⟩

theorem cofactorExponentCheck_eq_of_modEq_aligned_powers (c p a e : ℕ)
    (hc : 7 ≤ c) (hp : 0 < p)
    (hmod : p ^ a ≡ p ^ e [MOD alignedCofactorModulus c]) :
    cofactorExponentCheck c p a = cofactorExponentCheck c p e := by
  rw [cofactorExponentCheck_eq c p a hc hp, cofactorExponentCheck_eq c p _ hc hp]
  apply cofactorPrimePowerCheck_eq_of_congruences c _ _ (by omega)
    (hc.trans (Nat.le_mul_of_pos_right _ (pow_pos hp _)))
    (hc.trans (Nat.le_mul_of_pos_right _ (pow_pos hp _)))
  intro q hq
  obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  exact (cofactor_inputs_congruent_iff c _ _ (by omega)).mpr
    hmod q hqprime hqd

/-- A cycle certified modulo the alignment modulus is enough for the
cofactor tests. Cancellation of the cofactor can shorten the period. -/
theorem cofactorExponentCheck_eq_of_repeated_aligned_power (c p start period a : ℕ)
    (hc : 7 ≤ c) (hp : 0 < p) (hstart : start ≤ a)
    (hcycle : p ^ (start + period) ≡ p ^ start [MOD alignedCofactorModulus c]) :
    cofactorExponentCheck c p a = cofactorExponentCheck c p (start + (a - start) % period) := by
  exact cofactorExponentCheck_eq_of_modEq_aligned_powers c p a _ hc hp
    (power_modEq_of_repeated_power _ p start period a hstart hcycle)

/-- The finite prefix and one cycle contain a representative for
every exponent, with alignment also preserved by the congruence. -/
theorem cofactor_aligned_power_cycle_representative (c p a start period : ℕ) (hp : 0 < period)
    (hcycle : p ^ (start + period) ≡ p ^ start [MOD alignedCofactorModulus c]) :
    ∃ i : Fin (start + period), p ^ a ≡ p ^ i.val [MOD alignedCofactorModulus c] := by
  by_cases hlt : a < start
  · exact ⟨⟨a, by omega⟩, Nat.ModEq.refl _⟩
  · have hr := Nat.mod_lt (a - start) hp
    exact ⟨⟨start + (a - start) % period, by omega⟩,
      power_modEq_of_repeated_power _ p start period a (by omega) hcycle⟩

/-- Every base has a repeated power residue among the first M + 1
powers modulo the cofactor's local modulus M. -/
theorem cofactorExponentCheck_cycle_exists (c p : ℕ) :
    ∃ start period : ℕ, 0 < period ∧ start + period ≤ cofactorLocalModulus c ∧
      p ^ (start + period) ≡ p ^ start [MOD cofactorLocalModulus c] := by
  let M := cofactorLocalModulus c
  have hM : 0 < M := Nat.pos_of_ne_zero (cofactorLocalModulus_ne_zero c)
  let f (i : Fin (M + 1)) : Fin M := ⟨p ^ i.val % M, Nat.mod_lt _ hM⟩
  obtain ⟨i, j, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hmod : p ^ i.val ≡ p ^ j.val [MOD M] := congrArg Fin.val hEq
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h | h
  · have hj := j.isLt
    refine ⟨i.val, j.val - i.val, by omega, by omega, ?_⟩
    rw [Nat.add_sub_of_le h.le]
    exact hmod.symm
  · have hi := i.isLt
    refine ⟨j.val, i.val - j.val, by omega, by omega, ?_⟩
    rw [Nat.add_sub_of_le h.le]
    exact hmod

/-- The first exponent of a power cycle modulo M is at least the
multiplicity of p in M. The cycle length is governed by the
part of M coprime to p. -/
theorem cofactorPowerCycle_iff (c p start period : ℕ) (hp : p.Prime) (hperiod : 0 < period) :
    let M := cofactorLocalModulus c
    p ^ (start + period) ≡ p ^ start [MOD M] ↔
      M.factorization p ≤ start ∧ p ^ period ≡ 1 [MOD ordCompl[p] M] := by
  let M := cofactorLocalModulus c
  let b := M.factorization p
  let m := ordCompl[p] M
  have hM : M ≠ 0 := cofactorLocalModulus_ne_zero c
  have hsplit : p ^ b * m = M := Nat.ordProj_mul_ordCompl_eq_self M p
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hM
  change _ ≡ _ [MOD M] ↔ b ≤ start ∧ _ ≡ _ [MOD m]
  rw [← hsplit, ← Nat.modEq_and_modEq_iff_modEq_mul (hcop.pow_left b)]
  constructor
  · rintro ⟨hb, hm⟩
    have hle : p ^ start ≤ p ^ (start + period) := Nat.pow_le_pow_right hp.pos (by omega)
    have hdiv := (Nat.modEq_iff_dvd' hle).mp hb.symm
    rw [pow_add, ← Nat.mul_sub_one] at hdiv
    have hup : p.Coprime (p ^ period - 1) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have hpow : p ∣ p ^ period := dvd_pow_self p hperiod.ne'
      have hone := Nat.dvd_sub hpow hd
      rw [Nat.sub_sub_self (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))] at hone
      exact hp.not_dvd_one hone
    have hpow := (hup.pow_left b).dvd_of_dvd_mul_right hdiv
    refine ⟨(Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpow, ?_⟩
    apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_left start).symm
    simpa only [pow_add, mul_one] using hm
  · rintro ⟨hb, hm⟩
    have hzero (a : ℕ) (ha : b ≤ a) : p ^ a ≡ 0 [MOD p ^ b] :=
      Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p ha)
    refine ⟨(hzero (start + period) (by omega)).trans (hzero start hb).symm, ?_⟩
    simpa only [pow_add, mul_one] using hm.mul_left (p ^ start)

/-- Euler's theorem gives a concrete cycle starting at the least
possible exponent for the power residues. -/
theorem cofactorPowerCycle_totient (c p : ℕ) (hp : p.Prime) :
    let M := cofactorLocalModulus c
    let start := M.factorization p
    let period := (ordCompl[p] M).totient
    0 < period ∧ p ^ (start + period) ≡ p ^ start [MOD M] := by
  let M := cofactorLocalModulus c
  let period := (ordCompl[p] M).totient
  have hM : M ≠ 0 := cofactorLocalModulus_ne_zero c
  have hpos : 0 < period := Nat.totient_pos.mpr (Nat.ordCompl_pos p hM)
  refine ⟨hpos, (cofactorPowerCycle_iff c p _ period hp hpos).mpr ⟨le_rfl, ?_⟩⟩
  exact Nat.ModEq.pow_totient (Nat.coprime_ordCompl hp hM)

/-- A certified shorter period can replace Euler's totient in the
finite cofactor screen. -/
theorem cofactorExponentCheck_eq_mod_of_pow_eq_one (c p a period : ℕ)
    (hc : 7 ≤ c) (hp : 0 < p) (hperiod : p ^ period ≡ 1 [MOD alignedCofactorModulus c]) :
    cofactorExponentCheck c p a = cofactorExponentCheck c p (a % period) := by
  rw [cofactorExponentCheck_eq c p a hc hp, cofactorExponentCheck_eq c p _ hc hp]
  exact cofactorPrimePowerCheck_eq_mod_of_pow_eq_one c p a period hc hp hperiod

theorem cofactorExponentCheck_eq_mod_period (c p a : ℕ)
    (hc : 7 ≤ c) (hp : p.Prime) (hcp : c < p) :
    let period := (alignedCofactorModulus c).totient
    cofactorExponentCheck c p a = cofactorExponentCheck c p (a % period) := by
  dsimp only
  rw [cofactorExponentCheck_eq c p a hc hp.pos,
    cofactorExponentCheck_eq c p _ hc hp.pos]
  exact cofactorPrimePowerCheck_eq_mod_period c p a hc hp hcp

/-- The zero exponent residue makes c aligned in c * p^a. In the
unaligned branch that residue can be omitted from the screen. -/
theorem cofactor_aligned_of_exponent_period_dvd (c p a : ℕ)
    (hc : c ≠ 0) (hp : p.Prime) (hcp : c < p)
    (ha : (alignedCofactorModulus c).totient ∣ a) :
    ∀ q : ℕ, q.Prime → q ∣ c →
      c * p ^ a ≡ c [MOD (q ^ (2 * c.factorization q)).totient] := by
  obtain ⟨k, rfl⟩ := ha
  have hcop := coprime_alignedCofactorModulus_of_lt_prime c p hc hp hcp
  have hpow : p ^ ((alignedCofactorModulus c).totient * k) ≡ 1 [MOD alignedCofactorModulus c] := by
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hcop).pow k
  have hpos : 1 ≤ p ^ ((alignedCofactorModulus c).totient * k) :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  exact (aligned_cofactor_iff c _ hc hpos).mpr
    (Nat.modEq_zero_iff_dvd.mp (hpow.sub hpos le_rfl (Nat.ModEq.refl 1)))

private theorem cofactor_period_pos (c p : ℕ) (hc : c ≠ 0) (hp : p.Prime) (hcp : c < p) :
    0 < (alignedCofactorModulus c).totient := by
  have hcop := coprime_alignedCofactorModulus_of_lt_prime c p hc hp hcp
  apply Nat.totient_pos.mpr
  apply Nat.pos_of_ne_zero
  intro hzero
  rw [hzero, Nat.coprime_zero_right] at hcop
  exact hp.ne_one hcop

/-- If every exponent residue fails at a prime of c, the entire
family c * p^a is excluded. -/
theorem not_quartic_zero_of_cofactor_exponent_screen
    (transfer : BernoulliTotientTransfer) (c p a : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hcp : c < p)
    (hscreen : ∀ i : Fin (alignedCofactorModulus c).totient,
      cofactorExponentCheck c p i.val = false) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  intro hz
  have htrue := cofactorPrimePowerCheck_reduced_exponent_of_quartic_zero transfer c p a hc7 hc hp hcp hz
  have hperiod := cofactor_period_pos c p (by omega) hp hcp
  have hfalse := hscreen ⟨a % (alignedCofactorModulus c).totient, Nat.mod_lt _ hperiod⟩
  rw [cofactorExponentCheck_eq c p _ hc7 hp.pos] at hfalse
  change cofactorPrimePowerCheck c (c * p ^ (a % (alignedCofactorModulus c).totient)) = true at htrue
  exact Bool.noConfusion (hfalse.symm.trans htrue)

/-- For an unaligned cofactor, only nonzero exponent residues need to
fail the cofactor screen. -/
theorem not_quartic_zero_of_unaligned_cofactor_exponent_screen
    (transfer : BernoulliTotientTransfer) (c p a : ℕ)
    (hc7 : 7 ≤ c) (hc : Odd c) (hp : p.Prime) (hcp : c < p)
    (hnot : ¬ ∀ q : ℕ, q.Prime → q ∣ c →
      c * p ^ a ≡ c [MOD (q ^ (2 * c.factorization q)).totient])
    (hscreen : ∀ i : Fin (alignedCofactorModulus c).totient, i.val ≠ 0 →
      cofactorExponentCheck c p i.val = false) :
    ¬ (c * p ^ a) ^ 4 ∣ ∑ i ∈ Ico 1 (c * p ^ a), i ^ (c * p ^ a - 2) := by
  intro hz
  let period := (alignedCofactorModulus c).totient
  let i : Fin period := ⟨a % period, Nat.mod_lt _ (cofactor_period_pos c p (by omega) hp hcp)⟩
  have hi : i.val ≠ 0 := fun h =>
    hnot (cofactor_aligned_of_exponent_period_dvd c p a (by omega) hp hcp (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hfalse := hscreen i hi
  rw [cofactorExponentCheck_eq c p i.val hc7 hp.pos] at hfalse
  have htrue := cofactorPrimePowerCheck_reduced_exponent_of_quartic_zero transfer c p a hc7 hc hp hcp hz
  exact Bool.noConfusion (hfalse.symm.trans htrue)

end OMA.A284760
